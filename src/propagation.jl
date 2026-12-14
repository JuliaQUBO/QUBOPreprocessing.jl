# This Source Code Form is subject to the terms of the Mozilla Public
# License, v. 2.0. If a copy of the MPL was not distributed with this
# file, You can obtain one at https://mozilla.org/MPL/2.0/.

"""
    PropagationReport

Bounded-call result with generation/checkpoint, `stop_reason`, examined
`candidates`, `edge_visits`, new `deductions`, reserved `exact_work`, raw
`pending` queue entries and cumulative propagation `totals`. Counters measure
executed/reserved work and are not undone by model rollback. Caller updates,
initial construction, proof export and verification remain separate boundaries.
"""
struct PropagationReport
    generation::Generation
    checkpoint::Checkpoint
    stop_reason::Symbol
    candidates::Int
    edge_visits::Int
    deductions::Int
    exact_work::Int
    pending::Int
    totals::NamedTuple{(:candidates,:edge_visits,:exact_work),Tuple{Int,Int,Int}}
end
generation(r::PropagationReport) = r.generation

function _propagation_report!(ws,reason,candidates,edges,deductions,exact;pending=nothing)
    st = ws._state
    st.total_candidates += candidates
    st.total_edges += edges
    st.total_exact += exact
    pend = pending === nothing ? (length(st.queue)-st.head+1) : pending
    return PropagationReport(generation(ws),checkpoint(ws),reason,candidates,edges,deductions,exact,
        pend,
        (candidates=st.total_candidates,edge_visits=st.total_edges,exact_work=st.total_exact))
end

function _pop_queue!(ws::Workspace)
    st = ws._state
    st.serial == typemax(UInt64) && throw(ArgumentError("trail serial exhausted; reset workspace"))
    i = st.queue[st.head]
    entry = _UndoQueue(st.serial+1,length(st.fixes),i,st.head,st.queued[i],Int8(0))
    _reserve!(st.trail,length(st.trail)+1)
    push!(st.trail,entry)
    st.serial += 1
    st.queued[i] = false
    st.head += 1
    return nothing
end

function _pop_elim_queue!(ws::Workspace, b::Int, blocked_fill::Int=typemax(Int))
    st = ws._state
    st.serial == typemax(UInt64) && throw(ArgumentError("trail serial exhausted; reset workspace"))
    q = st.elim_queues[b]
    qd = st.elim_queued[b]
    h = st.elim_heads[b]
    i = q[h]
    entry = _UndoQueue(
        st.serial + 1, length(st.fixes), i, h, qd[i],
        Int8(b), st.elim_blocked_fill[b][i], false,
    )
    _reserve!(st.trail, length(st.trail) + 1)
    push!(st.trail, entry)
    st.serial += 1
    qd[i] = false
    blocked_fill < typemax(Int) && push!(st.elim_deferred[b], i)
    st.elim_blocked_fill[b][i] = blocked_fill
    st.elim_heads[b] = h + 1
    return nothing
end

function _pop_rel_queue!(ws::Workspace, blocked_fill::Int=typemax(Int), checked_weak::Bool=true)
    st = ws._state
    st.serial == typemax(UInt64) && throw(ArgumentError("trail serial exhausted; reset workspace"))
    u = st.rel_queue[st.rel_head]
    entry = _UndoQueue(
        st.serial + 1, length(st.fixes), u, st.rel_head, st.rel_queued[u],
        Int8(-1), st.rel_blocked_fill[u], st.rel_checked_weak[u],
    )
    _reserve!(st.trail, length(st.trail) + 1)
    push!(st.trail, entry)
    st.serial += 1
    st.rel_queued[u] = false
    blocked_fill < typemax(Int) && push!(st.rel_deferred, u)
    !checked_weak && push!(st.rel_weak_deferred, u)
    if st.rel_checked_weak[u] != checked_weak
        st.unweak_rel_count += checked_weak ? -1 : 1
    end
    st.rel_blocked_fill[u] = blocked_fill
    st.rel_checked_weak[u] = checked_weak
    st.rel_head += 1
    return nothing
end

function _deferred_rel_eligible(st::_Incremental, u::Int, mf::Int, allow_weak::Bool)
    return st.fixed[u] == 2 && st.degrees[u] >= 1 && !st.rel_queued[u] &&
           ((st.rel_blocked_fill[u] < typemax(Int) && mf >= st.rel_blocked_fill[u]) ||
            (allow_weak && !st.rel_checked_weak[u]))
end

function _next_deferred_rel(st::_Incremental, mf::Int, allow_weak::Bool)
    list = (allow_weak && st.unweak_rel_count > 0) ? view(st.rel_queue, 1:(st.rel_head - 1)) : st.rel_deferred
    @inbounds for u in list
        _deferred_rel_eligible(st, u, mf, allow_weak) && return u
    end
    return 0
end

function _count_deferred_rel(st::_Incremental, mf::Int, allow_weak::Bool)
    list = (allow_weak && st.unweak_rel_count > 0) ? view(st.rel_queue, 1:(st.rel_head - 1)) : st.rel_deferred
    cnt = 0
    @inbounds for idx in eachindex(list)
        u = list[idx]
        if _deferred_rel_eligible(st, u, mf, allow_weak)
            !(u in view(list, 1:(idx - 1))) && (cnt += 1)
        end
    end
    return cnt
end

function _requeue_deferred_rel!(ws::Workspace, mf::Int, allow_weak::Bool)
    st = ws._state
    use_full = allow_weak && st.unweak_rel_count > 0
    limit = use_full ? (st.rel_head - 1) : length(st.rel_deferred)
    @inbounds for idx in 1:limit
        u = use_full ? st.rel_queue[idx] : st.rel_deferred[idx]
        if _deferred_rel_eligible(st, u, mf, allow_weak)
            st.serial == typemax(UInt64) && throw(ArgumentError("trail serial exhausted; reset workspace"))
            entry = _UndoQueue(
                st.serial + 1, length(st.fixes), u, st.rel_head, false,
                Int8(-2), st.rel_blocked_fill[u], st.rel_checked_weak[u],
            )
            _reserve!(st.trail, length(st.trail) + 1)
            _reserve!(st.rel_queue, length(st.rel_queue) + 1)
            push!(st.trail, entry)
            st.serial += 1
            push!(st.rel_queue, u)
            st.rel_queued[u] = true
        end
    end
    return nothing
end

function _contraction_fill(st::_Incremental, elim::Int, rep::Int)
    fill = 0
    for (w, q) in st.adjacency[elim]
        (w != rep && st.fixed[w] == 2 && !iszero(q)) || continue
        haskey(st.adj_pos[rep], w) || (fill += 1)
    end
    return fill
end

function _next_elim_bucket(st::_Incremental, max_degree::Int; min_bucket::Int=1)
    @inbounds for b in min_bucket:(max_degree + 1)
        st.elim_heads[b] <= length(st.elim_queues[b]) && return b
    end
    return 0
end

function _elimination_fill(st::_Incremental, quad_deltas)
    fill = 0
    for (a, b, dq) in quad_deltas
        iszero(dq) && continue
        pos = get(st.adj_pos[a], b, 0)
        (pos == 0 || iszero(st.adjacency[a][pos].second)) && (fill += 1)
    end
    return fill
end

function _deferred_elim_eligible(ws::Workspace, b::Int, u::Int, mf::Int)
    st = ws._state
    return st.fixed[u] == 2 && st.degrees[u] == b - 1 && !st.elim_queued[b][u] &&
           (b < 4 || _is_quadratic_deg3(ws, u)) &&
           st.elim_blocked_fill[b][u] < typemax(Int) && mf >= st.elim_blocked_fill[b][u]
end

function _next_deferred_elim(ws::Workspace, md::Int, mf::Int; min_bucket::Int=1)
    st = ws._state
    @inbounds for b in min_bucket:(md + 1)
        for u in st.elim_deferred[b]
            _deferred_elim_eligible(ws, b, u, mf) && return b
        end
    end
    return 0
end

function _count_deferred_elim(ws::Workspace, md::Int, mf::Int; min_bucket::Int=1)
    st = ws._state
    cnt = 0
    @inbounds for b in min_bucket:(md + 1)
        q = st.elim_deferred[b]
        for idx in eachindex(q)
            u = q[idx]
            if _deferred_elim_eligible(ws, b, u, mf)
                !(u in view(q, 1:(idx - 1))) && (cnt += 1)
            end
        end
    end
    return cnt
end

function _requeue_deferred_elim!(ws::Workspace, md::Int, mf::Int; min_bucket::Int=1)
    st = ws._state
    @inbounds for b in min_bucket:(md + 1)
        q = st.elim_queues[b]
        for u in st.elim_deferred[b]
            if _deferred_elim_eligible(ws, b, u, mf)
                st.serial == typemax(UInt64) && throw(ArgumentError("trail serial exhausted; reset workspace"))
                entry = _UndoQueue(
                    st.serial + 1, length(st.fixes), u, st.elim_heads[b], false,
                    Int8(b + 4), st.elim_blocked_fill[b][u], false,
                )
                _reserve!(st.trail, length(st.trail) + 1)
                _reserve!(q, length(q) + 1)
                push!(st.trail, entry)
                st.serial += 1
                push!(q, u)
                st.elim_queued[b][u] = true
            end
        end
    end
    return nothing
end

function _cached_step(ws::Workspace,i::Int,direction::Int;allow_weak::Bool=false)
    st = ws._state
    return _cached_integer_step(ws, st, st.numeric, i, direction; allow_weak)
end

function _cached_integer_step(ws::Workspace, st::_Incremental, numeric::_IntegerState{I},
                              i::Int, direction::Int; allow_weak::Bool=false) where {I<:Integer}
    direction == 0 && return nothing
    lower,upper = direction > 0 ? (numeric.lower[i],numeric.upper[i]) : (-numeric.upper[i],-numeric.lower[i])
    value = _strict_value(lower,upper,ws._snapshot.domain)
    if value !== nothing
        return DominanceStep(i,value,_physical(st, lower),_physical(st, upper),deepcopy(_physical(st, numeric.constant)),
                             st.proof_count,:exact,length(st.callers),:strong)
    end
    if allow_weak
        wval = _weak_value(lower,upper,ws._snapshot.domain)
        wval === nothing && return nothing
        return DominanceStep(i,wval,_physical(st, lower),_physical(st, upper),deepcopy(_physical(st, numeric.constant)),
                             st.proof_count,:exact,length(st.callers),:weak)
    end
    return nothing
end

function _dominance_interval_strict(ws::Workspace, i::Int, direction::Int)
    st, s = ws._state, ws._snapshot
    lo, hi = _enclose_grid(st, direction * st.fields[i])
    for (j, q) in st.adjacency[i]
        st.fixed[j] == 2 || continue
        c_lo, c_hi = _enclose_grid(st, direction * q)
        if s.domain === QT.BoolDomain
            a, b = min(0.0, c_lo), max(0.0, c_hi)
        else
            m = max(abs(c_lo), abs(c_hi))
            a, b = -m, m
        end
        lo = prevfloat(lo + a)
        hi = nextfloat(hi + b)
    end
    return isfinite(lo) && isfinite(hi) && _strict_value(lo, hi, s.domain) !== nothing
end

function _step_dominance_queue!(
    ws::Workspace,
    direction::Int,
    allow_weak::Bool,
    rem_work::Int,
    rem_exact::Int,
    deadline_ns;
    allow_exact_fallback::Bool=true,
)
    st = ws._state
    _expired(deadline_ns) && return (:deadline, 0, 0, 0, 0, 0)
    rem_work > 0 || return (:work_limit, 0, 0, 0, 0, 0)
    i = st.queue[st.head]
    if st.fixed[i] == 2 && direction != 0
        rem_exact > 0 || return (:verification_limit, 0, 0, 0, 0, 0)
    end
    if st.fixed[i] != 2 || direction == 0
        _pop_queue!(ws)
        return (:continue, 1, 0, 0, 0, 0)
    end
    dc, de, dx = 1, 0, 1
    step = _cached_step(ws, i, direction; allow_weak)
    if step === nothing && allow_weak
        allow_exact_fallback || return (:unsupported_arithmetic, dc, de, 0, dx, 1)
        m_step, m_reason, _, m_visits, _, m_exact = _marginal_dominance_witness(
            ws, i, nothing, nothing, direction, 0, 0,
            rem_work - dc, rem_exact - dx,
            deadline_ns, st.proof_count, length(st.callers),
        )
        de += m_visits
        dx += m_exact
        m_reason in (:work_limit, :verification_limit, :deadline) && return (m_reason, dc, de, 0, dx, 1)
        step = m_step
    end
    if step === nothing
        _pop_queue!(ws)
        return (:continue, dc, de, 0, dx, 0)
    end
    dfb = (step.persistency === :weak || step.method === :marginal || !_dominance_interval_strict(ws, i, direction)) ? 1 : 0
    (!allow_exact_fallback && dfb > 0) && return (:unsupported_arithmetic, dc, de, 0, dx, 1)
    degree = length(st.adjacency[i])
    degree <= rem_work - dc - de || return (:work_limit, dc, de, 0, dx, dfb)
    remaining = rem_exact - dx
    remaining >= 1 && degree <= (remaining - 1) ÷ 3 || return (:verification_limit, dc, de, 0, dx, dfb)
    reserved = 1 + 3 * degree
    st.serial <= typemax(UInt64) - 2 || throw(ArgumentError("trail serial exhausted; reset workspace"))
    _reserve!(st.trail, length(st.trail) + 2)
    result = _fix!(ws, i, step.value; proof=step, max_work=rem_work - dc - de, deadline_ns)
    de += result.edge_visits
    dx += reserved
    result.stop_reason === :applied || return (result.stop_reason, dc, de, 0, dx, dfb)
    _pop_queue!(ws)
    return (:applied, dc, de, 1, dx, dfb)
end

"""
    propagate!(ws; map=nothing, allow_weak=false, max_work=typemax(Int),
               max_deductions=typemax(Int), max_exact_work=typemax(Int),
               deadline_ns=nothing)

Run deterministic dominance propagation on a workspace selected with
`rules=:dominance`, optionally validating and operating through a
[`DomainGaugeMap`](@ref). By default (`allow_weak=false`), only strong strict
dominance is applied (`:strong` persistency). When `allow_weak=true`, weak
optimum-preserving restrictions are also applied sequentially on the evolving
residual so later candidates are always re-evaluated against already-applied
steps.
"""
function propagate!(ws::Workspace;map::Union{Nothing,DomainGaugeMap}=nothing,
                     allow_weak::Bool=false,
                     max_work=typemax(Int),max_deductions=typemax(Int),
                     max_exact_work=typemax(Int),deadline_ns=nothing)
    _limits(max_work,deadline_ns)
    _limits(max_deductions,deadline_ns)
    _limits(max_exact_work,deadline_ns)
    map === nothing || _validate_domain_map(ws, map)
    st = ws._state
    st.rules === :dominance || throw(ArgumentError("select Workspace(model; rules=:dominance)"))
    candidates,edges,deductions,exact = 0,0,0,0
    finish(reason) = _propagation_report!(ws,reason,candidates,edges,deductions,exact)
    direction = _direction(ws._snapshot)
    while st.head <= length(st.queue)
        _expired(deadline_ns) && return finish(:deadline)
        deductions < max_deductions || return finish(:deduction_limit)
        status, dc, de, dd, dx = _step_dominance_queue!(
            ws, direction, allow_weak,
            Int(max_work - candidates - edges), Int(max_exact_work - exact), deadline_ns,
        )
        candidates += dc
        edges += de
        deductions += dd
        exact += dx
        status in (:applied, :continue) || return finish(status)
    end
    return finish(:quiescent)
end

"""
    apply_dominance!(ws, label; value=nothing, map=nothing, allow_weak=false,
                     max_work=typemax(Int), max_exact_work=typemax(Int), deadline_ns=nothing)

Certify and transactionally commit one unary dominance fixing on `ws`, recording
a [`DominanceStep`](@ref) on the reversible trail. Returns an [`UpdateReport`](@ref).
"""
function apply_dominance!(ws::Workspace, label;
                          value=nothing,
                          map::Union{Nothing,DomainGaugeMap}=nothing,
                          allow_weak::Bool=false,
                          max_work=typemax(Int), max_exact_work=typemax(Int), deadline_ns=nothing)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    map === nothing || _validate_domain_map(ws, map)
    i = _variable(ws, label)
    st = ws._state
    raw_step, reason, _, visits, _, _ = _dominance_witness(
        ws, i; map, allow_weak, value, max_work, max_exact_work, deadline_ns,
        predecessors=st.proof_count, scope_length=length(st.callers),
    )
    raw_step === nothing && return UpdateReport(reason, visits, 0)
    step = if map === nothing
        raw_step
    elseif raw_step.method === :marginal
        dm = map.gauge[i] * raw_step.lower
        DominanceStep(i, raw_step.value, deepcopy(dm), deepcopy(dm), deepcopy(_physical(st, st.constant)),
                      raw_step.predecessors, :marginal, raw_step.scope_length, raw_step.persistency)
    else
        new_lo, new_hi = _convert_step_bounds(ws._snapshot, raw_step, map, nothing)
        DominanceStep(i, raw_step.value, new_lo, new_hi, deepcopy(_physical(st, st.constant)),
                      raw_step.predecessors, raw_step.method, raw_step.scope_length, raw_step.persistency)
    end
    rep = _fix!(ws, i, step.value; proof=step, max_work=max_work - visits, deadline_ns)
    return UpdateReport(rep.stop_reason, visits + rep.edge_visits, rep.changed)
end

"""
    ProbingReport

Bounded-call probing result with `generation`, `checkpoint`, `stop_reason`,
probed `candidates`, `edge_visits`, committed `deductions`, `exact_fallbacks`,
`exact_work`, remaining `pending` candidate count, and cumulative workspace
`totals`. Counters measure executed work and are not undone by model rollback.
"""
struct ProbingReport
    generation::Generation
    checkpoint::Checkpoint
    stop_reason::Symbol
    candidates::Int
    edge_visits::Int
    deductions::Int
    exact_fallbacks::Int
    exact_work::Int
    pending::Int
    totals::NamedTuple{(:candidates,:edge_visits,:exact_work),Tuple{Int,Int,Int}}
end
generation(r::ProbingReport) = r.generation

function _probing_report!(ws::Workspace, reason::Symbol, candidates::Int, edges::Int,
                          deductions::Int, fallbacks::Int, exact::Int; pending::Int=0)
    st = ws._state
    st.total_candidates += candidates
    st.total_edges += edges
    st.total_exact += exact
    return ProbingReport(
        generation(ws), checkpoint(ws), reason,
        candidates, edges, deductions, fallbacks, exact, pending,
        (candidates=st.total_candidates, edge_visits=st.total_edges, exact_work=st.total_exact),
    )
end

const _MIN_FLOAT_SPIN_COEFF = floatmin(Float64) * 1e16

@inline _float_spin_coupling(ws::Workspace, q::_Exact) =
    ws._snapshot.domain === QT.SpinDomain ? Float64(q) : 0.25 * Float64(q)

@inline _float_spin_coupling(ws::Workspace, q::Integer) =
    ws._snapshot.domain === QT.SpinDomain ? _physical_float(ws._state, q) : 0.25 * _physical_float(ws._state, q)

@inline _spin_field_numerator(ws::Workspace, i::Int) =
    ws._snapshot.domain === QT.SpinDomain ? ws._state.fields[i] : ws._state.dual_fields[i]

function _can_use_float_spin_heuristic(ws::Workspace, indices::Vector{Int}; deadline_ns=nothing)
    st = ws._state
    total_abs = 0.0
    scanned = 0
    @inbounds for i in indices
        scanned += 1
        # On expiry the answer is false; callers check the deadline before the exact path
        _poll_expired(scanned, deadline_ns) && return false
        h_raw = _spin_field_numerator(ws, i)
        if !iszero(h_raw)
            hf = _physical_float(st, h_raw)
            (isfinite(hf) && abs(hf) >= _MIN_FLOAT_SPIN_COEFF) || return false
            total_abs += abs(hf)
        end
        for (j, q) in st.adjacency[i]
            scanned += 1
            _poll_expired(scanned, deadline_ns) && return false
            (st.fixed[j] == 2 && !iszero(q)) || continue
            jf = _float_spin_coupling(ws, q)
            (isfinite(jf) && abs(jf) >= _MIN_FLOAT_SPIN_COEFF) || return false
            total_abs += abs(jf)
        end
    end
    return isfinite(total_abs) && total_abs < 1e290
end

function _try_build_float_spin_subproblem(ws::Workspace, free_vars::Vector{Int}; deadline_ns=nothing)
    st = ws._state
    n = length(ws._snapshot.labels)
    h_f = zeros(Float64, n)
    l1_f = zeros(Float64, n)
    adj_f = [Tuple{Int,Float64}[] for _ in 1:n]
    total_abs = 0.0
    scanned = 0
    @inbounds for i in free_vars
        scanned += 1
        _poll_expired(scanned, deadline_ns) && return nothing
        h_raw = _spin_field_numerator(ws, i)
        if !iszero(h_raw)
            hf = _physical_float(st, h_raw)
            (isfinite(hf) && abs(hf) >= _MIN_FLOAT_SPIN_COEFF) || return nothing
            h_f[i] = hf
            total_abs += abs(hf)
        end
        ai = adj_f[i]
        sizehint!(ai, length(st.adjacency[i]))
        l1 = 0.0
        for (j, q) in st.adjacency[i]
            scanned += 1
            _poll_expired(scanned, deadline_ns) && return nothing
            (st.fixed[j] == 2 && !iszero(q)) || continue
            jf = _float_spin_coupling(ws, q)
            (isfinite(jf) && abs(jf) >= _MIN_FLOAT_SPIN_COEFF) || return nothing
            push!(ai, (j, jf))
            abs_jf = abs(jf)
            l1 += abs_jf
            total_abs += abs_jf
        end
        l1_f[i] = l1
    end
    (isfinite(total_abs) && total_abs < 1e290) || return nothing
    return h_f, adj_f, l1_f
end

function _polish_spin_state_float!(
    spin_s::Vector{Int},
    free_vars::Vector{Int},
    h_f::Vector{Float64},
    adj_f::Vector{Vector{Tuple{Int,Float64}}},
    l1_f::Vector{Float64},
    direction::Int,
    mf::Int;
    deadline_ns=nothing,
)
    n = length(h_f)
    eff_h = zeros(Float64, n)
    @inbounds for i in free_vars
        eh = h_f[i]
        for (j, j_ij) in adj_f[i]
            eh += j_ij * spin_s[j]
        end
        eff_h[i] = eh
    end
    dir_f = Float64(direction)
    for _ in 1:mf
        # Stopping early still leaves a feasible witness state
        _expired(deadline_ns) && break
        best_i = 0
        best_gain = 0.0
        @inbounds for i in free_vars
            gain = (2.0 * dir_f * spin_s[i]) * eff_h[i]
            tol = 1e-12 * (abs(h_f[i]) + l1_f[i])
            if gain > tol && gain > best_gain + 1e-12 * best_gain
                best_gain = gain
                best_i = i
            end
        end
        best_i == 0 && break
        new_s = -spin_s[best_i]
        spin_s[best_i] = new_s
        two_new_s = 2.0 * new_s
        @inbounds for (j, j_ij) in adj_f[best_i]
            eff_h[j] += two_new_s * j_ij
        end
    end
    energy = 0.0
    @inbounds for i in free_vars
        energy += (h_f[i] + eff_h[i]) * spin_s[i]
    end
    return 0.5 * dir_f * energy
end

function _polish_spin_state!(
    spin_s::Vector{Int},
    ws::Workspace,
    free_vars::Vector{Int},
    direction::Int,
    mf::Int;
    deadline_ns=nothing,
)
    st = ws._state
    n = length(ws._snapshot.labels)
    eff_h = Vector{_Exact}(undef, n)
    # Interrupted before the energy is known: `nothing`, with spin_s unchanged
    scanned = 0
    @inbounds for i in free_vars
        eh = _spin_field(ws, i)
        for (j, q) in st.adjacency[i]
            scanned += 1
            _poll_expired(scanned, deadline_ns) && return nothing
            (st.fixed[j] == 2 && !iszero(q)) || continue
            eh += _spin_coupling(ws, q) * spin_s[j]
        end
        eff_h[i] = eh
    end
    for _ in 1:mf
        _expired(deadline_ns) && break
        best_i = 0
        best_gain = _Exact(0)
        @inbounds for i in free_vars
            gain = (2 * direction * spin_s[i]) * eff_h[i]
            if gain > best_gain
                best_gain = gain
                best_i = i
            end
        end
        best_i == 0 && break
        new_s = -spin_s[best_i]
        spin_s[best_i] = new_s
        two_new_s = 2 * new_s
        @inbounds for (j, q) in st.adjacency[best_i]
            (st.fixed[j] == 2 && !iszero(q)) || continue
            eff_h[j] += two_new_s * _spin_coupling(ws, q)
        end
    end
    energy = _Exact(0)
    @inbounds for i in free_vars
        h_i = _spin_field(ws, i)
        energy += (h_i + eff_h[i]) * spin_s[i]
    end
    return direction * (energy // 2)
end

@inline _canon_zero(x::Float64, tol::Float64=0.0) =
    abs(x) <= tol ? 0.0 : (x == 0.0 ? 0.0 : x)

function _spin_seq_strictly_better(
    ws::Workspace,
    free_vars::Vector{Int},
    spin_seq::Vector{Int},
    spin_par::Vector{Int},
    h_f::Vector{Float64},
    adj_f::Vector{Vector{Tuple{Int,Float64}}},
    direction::Int;
    deadline_ns=nothing,
)
    dir_f = Float64(direction)
    delta_f = 0.0
    bound_f = 0.0
    any_diff = false
    @inbounds for i in free_vars
        s_seq = spin_seq[i]
        s_seq == spin_par[i] && continue
        any_diff = true
        hi = h_f[i]
        cut_sum = hi
        cut_abs = abs(hi)
        for (j, j_ij) in adj_f[i]
            spin_seq[j] == spin_par[j] || continue
            cut_sum += j_ij * spin_par[j]
            cut_abs += abs(j_ij)
        end
        delta_f += (2.0 * dir_f * s_seq) * cut_sum
        bound_f += 2.0 * cut_abs
    end
    any_diff || return false
    tol = 1e-11 * bound_f
    delta_f < -tol && return true
    delta_f > tol && return false
    st = ws._state
    delta_ex = _Exact(0)
    scanned = 0
    @inbounds for i in free_vars
        s_seq = spin_seq[i]
        s_seq == spin_par[i] && continue
        cut_ex = _spin_field(ws, i)
        for (j, q) in st.adjacency[i]
            # On expiry the parallel state is kept
            scanned += 1
            _poll_expired(scanned, deadline_ns) && return false
            (st.fixed[j] == 2 && spin_seq[j] == spin_par[j] && !iszero(q)) || continue
            cut_ex += _spin_coupling(ws, q) * spin_par[j]
        end
        delta_ex += s_seq * cut_ex
    end
    return direction * delta_ex < 0
end

function _coercive_field_witness_float_spin!(
    ws::Workspace,
    spin_s::Vector{Int},
    free_vars::Vector{Int},
    h_f::Vector{Float64},
    adj_f::Vector{Vector{Tuple{Int,Float64}}},
    l1_f::Vector{Float64},
    direction::Int,
    mf::Int,
    tie_break::Symbol,
    all_zero_h::Bool;
    sequential::Bool=true,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    deadline_ns=nothing,
)
    n = length(spin_s)
    _polish_spin_state_float!(spin_s, free_vars, h_f, adj_f, l1_f, direction, mf; deadline_ns)
    spin_best = spin_s
    if sequential && length(free_vars) > 1 && !_expired(deadline_ns)
        seq_order = copy(free_vars)
        tiers = zeros(Int, n)
        ratios_f = zeros(Float64, n)
        secondary_f = zeros(Float64, n)
        @inbounds for i in seq_order
            abs_h = _canon_zero(abs(h_f[i]))
            l1 = _canon_zero(l1_f[i])
            if l1 == 0.0
                tiers[i] = abs_h == 0.0 ? 0 : 2
                ratios_f[i] = abs_h
            else
                tiers[i] = 1
                ratios_f[i] = _canon_zero(abs_h / l1)
            end
            secondary_f[i] = abs_h
        end
        sort!(seq_order; by = i -> (tiers[i], ratios_f[i], secondary_f[i], _canon_zero(l1_f[i]), -i), rev = true)
        spin_seq = zeros(Int, n)
        cond_h_f = copy(h_f)
        accum_l1_f = zeros(Float64, n)
        assigned = falses(n)
        anchor_seeded = false
        @inbounds for (k, i) in enumerate(seq_order)
            # A partial sequential state is discarded
            _poll_expired(k, deadline_ns) && return spin_s, spin_best
            h_i = cond_h_f[i]
            g_i = map === nothing ? 1 : map.gauge[i]
            tie_spin = tie_break === :low ? -g_i : g_i
            if abs(h_i) <= 1e-12 * accum_l1_f[i]
                if all_zero_h && !anchor_seeded && !isempty(adj_f[i])
                    s_i = -tie_spin
                    anchor_seeded = true
                else
                    s_i = tie_spin
                end
            else
                s_i = (direction * h_i > 0.0) ? -1 : 1
            end
            spin_seq[i] = s_i
            assigned[i] = true
            for (j, j_ij) in adj_f[i]
                if !assigned[j]
                    cond_h_f[j] += j_ij * s_i
                    accum_l1_f[j] += abs(j_ij)
                end
            end
        end
        _polish_spin_state_float!(spin_seq, free_vars, h_f, adj_f, l1_f, direction, mf; deadline_ns)
        if _spin_seq_strictly_better(ws, free_vars, spin_seq, spin_s, h_f, adj_f, direction; deadline_ns)
            spin_best = spin_seq
        end
    end
    return spin_s, spin_best
end

function _lift_spin_witness(ws::Workspace, spin_s::Vector{Int})
    s, st = ws._snapshot, ws._state
    n = length(s.labels)
    is_bool = s.domain === QT.BoolDomain
    w = Vector{Int}(undef, n)
    low_orig = is_bool ? 0 : -1
    @inbounds for i in 1:n
        if st.fixed[i] == 2
            w[i] = is_bool ? ((spin_s[i] + 1) ÷ 2) : spin_s[i]
        elseif st.fixed[i] == low_orig || st.fixed[i] == 1
            w[i] = Int(st.fixed[i])
        else
            w[i] = low_orig
        end
    end
    for pos in st.callers
        e = st.trail[pos]::_UndoFix
        w[e.index] = e.value
    end
    for idx_fix in length(st.fixes):-1:1
        pos = st.fixes[idx_fix]
        entry = st.trail[pos]
        if entry isa _UndoFix && entry.proof === nothing
            w[entry.index] = entry.value
            continue
        end
        pstep = entry.proof
        pstep === nothing && continue
        if pstep isa Union{DominanceStep,ProbingStep,RoofDualityStep,SubmodularCutStep}
            w[pstep.variable] = pstep.value
        elseif pstep isa MaxCutStep
            if pstep.representative == 0
                w[pstep.eliminated] = pstep.value
            else
                s_v = is_bool ? (2 * w[pstep.representative] - 1) : w[pstep.representative]
                s_u = pstep.orig_sign * s_v
                w[pstep.eliminated] = is_bool ? ((s_u + 1) ÷ 2) : s_u
            end
        elseif pstep isa RelationStep
            s_v = is_bool ? (2 * w[pstep.representative] - 1) : w[pstep.representative]
            s_u = pstep.orig_sign * s_v
            w[pstep.eliminated] = is_bool ? ((s_u + 1) ÷ 2) : s_u
        elseif pstep isa EliminationStep
            t_idx = 1
            for (bit_pos, nbr) in enumerate(pstep.neighbors)
                w[nbr] == 1 && (t_idx += 1 << (bit_pos - 1))
            end
            w[pstep.variable] = pstep.table[t_idx]
        end
    end
    return w
end

function _coercive_field_witness_spins(
    ws::Workspace;
    polish::Bool=true,
    sequential::Bool=true,
    max_flips=1000,
    tie_break::Symbol=:low,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    deadline_ns=nothing,
)
    max_flips isa Integer && !(max_flips isa Bool) && 0 <= max_flips <= typemax(Int) ||
        throw(ArgumentError("max_flips must be a nonnegative machine-sized integer"))
    tie_break in (:low, :high) ||
        throw(ArgumentError("tie_break must be :low or :high"))
    map === nothing || _validate_domain_map(ws, map)
    s, st = ws._snapshot, ws._state
    n = length(s.labels)
    direction = _direction(s)
    spin_s = zeros(Int, n)
    free_vars = Int[]
    all_zero_h = true
    @inbounds for i in 1:n
        st.fixed[i] == 2 || continue
        push!(free_vars, i)
        h_i = _spin_field(ws, i)
        g_i = map === nothing ? 1 : map.gauge[i]
        tie_spin = tie_break === :low ? -g_i : g_i
        if direction == 0 || iszero(h_i)
            spin_s[i] = tie_spin
        else
            all_zero_h = false
            spin_s[i] = (direction * h_i > 0) ? -1 : 1
        end
    end
    mf = Int(max_flips)
    spin_best = spin_s
    # Past the deadline the field-aligned start is returned unpolished (still feasible)
    if polish && direction != 0 && !isempty(free_vars) && !_expired(deadline_ns)
        float_sub = _try_build_float_spin_subproblem(ws, free_vars; deadline_ns)
        if _expired(deadline_ns)
            # Keep the field-aligned start
        elseif float_sub !== nothing
            h_f, adj_f, l1_f = float_sub
            spin_s, spin_best = _coercive_field_witness_float_spin!(
                ws, spin_s, free_vars, h_f, adj_f, l1_f, direction, mf, tie_break, all_zero_h;
                sequential=sequential, map=map, deadline_ns=deadline_ns,
            )
        else
            e_par = _polish_spin_state!(spin_s, ws, free_vars, direction, mf; deadline_ns)
            spin_best = spin_s
            if sequential && length(free_vars) > 1 && !_expired(deadline_ns)
                seq_order = copy(free_vars)
                _order_probing_candidates!(ws, seq_order, spin_s, :coercive; deadline_ns)
                spin_seq = zeros(Int, n)
                cond_h = Vector{_Exact}(undef, n)
                assigned = falses(n)
                anchor_seeded = false
                @inbounds for i in free_vars
                    cond_h[i] = _spin_field(ws, i)
                end
                complete = true
                scanned = 0
                @inbounds for i in seq_order
                    # A partial sequential state is discarded
                    scanned += 1
                    if _poll_expired(scanned, deadline_ns)
                        complete = false
                        break
                    end
                    h_i = cond_h[i]
                    g_i = map === nothing ? 1 : map.gauge[i]
                    tie_spin = tie_break === :low ? -g_i : g_i
                    if iszero(h_i)
                        if all_zero_h && !anchor_seeded && st.degrees[i] > 0
                            s_i = -tie_spin
                            anchor_seeded = true
                        else
                            s_i = tie_spin
                        end
                    else
                        s_i = (direction * h_i > 0) ? -1 : 1
                    end
                    spin_seq[i] = s_i
                    assigned[i] = true
                    for (j, q) in st.adjacency[i]
                        scanned += 1
                        if _poll_expired(scanned, deadline_ns)
                            complete = false
                            break
                        end
                        (st.fixed[j] == 2 && !assigned[j] && !iszero(q)) || continue
                        cond_h[j] += _spin_coupling(ws, q) * s_i
                    end
                    complete || break
                end
                if complete && e_par !== nothing
                    e_seq = _polish_spin_state!(spin_seq, ws, free_vars, direction, mf; deadline_ns)
                    if e_seq !== nothing && e_seq < e_par
                        spin_best = spin_seq
                    end
                end
            end
        end
    end
    return spin_s, spin_best
end

function _coercive_field_witness_orig(
    ws::Workspace;
    polish::Bool=true,
    sequential::Bool=true,
    max_flips=1000,
    tie_break::Symbol=:low,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    deadline_ns=nothing,
)
    _, spin_best = _coercive_field_witness_spins(
        ws;
        polish=polish,
        sequential=sequential,
        max_flips=max_flips,
        tie_break=tie_break,
        map=map,
        deadline_ns=deadline_ns,
    )
    return _lift_spin_witness(ws, spin_best)
end

function _coercive_field_witness_pair(
    ws::Workspace;
    polish::Bool=true,
    max_flips=1000,
    tie_break::Symbol=:low,
    map::Union{Nothing,DomainGaugeMap}=nothing,
)
    spin_par, spin_best = _coercive_field_witness_spins(
        ws;
        polish=polish,
        sequential=true,
        max_flips=max_flips,
        tie_break=tie_break,
        map=map,
    )
    w_par = _lift_spin_witness(ws, spin_par)
    w_best = spin_best === spin_par ? copy(w_par) : _lift_spin_witness(ws, spin_best)
    if map !== nothing
        w_par = Int[_map_index_value(map, i, w_par[i]) for i in eachindex(w_par)]
        w_best = Int[_map_index_value(map, i, w_best[i]) for i in eachindex(w_best)]
    end
    return w_par, w_best
end

"""
    coercive_field_witness(ws::Workspace; polish=true, sequential=true,
                           max_flips=1000, tie_break=:low, map=nothing) -> Vector{Int}

Construct a deterministic parent-scope feasible witness vector for `ws` by
aligning each currently free variable with its conditioned Ising coercive field
``h_i`` under `sense(ws)` (`tie_break in (:low, :high)` for ``h_i = 0``),
comparing parallel field alignment against sequential `:coercive`-ordered
conditioned field alignment when `sequential=true` (breaking ``\\mathbb{Z}_2``
zero-field tie-break symmetry at the highest-``\\ell_1``-coupling anchor when
all free fields vanish) with up to `max_flips` steps of steepest 1-flip local
descent on the residual Ising Hamiltonian (`polish=true`), and lifting the
assignment in reverse trail order through all caller assumptions and committed
workspace reductions (and through `map` when provided).
"""
function coercive_field_witness(
    ws::Workspace;
    polish::Bool=true,
    sequential::Bool=true,
    max_flips=1000,
    tie_break::Symbol=:low,
    map::Union{Nothing,DomainGaugeMap}=nothing,
)
    w = _coercive_field_witness_orig(ws; polish, sequential, max_flips, tie_break, map)
    map === nothing && return w
    return Int[_map_index_value(map, i, w[i]) for i in eachindex(w)]
end

function _order_probing_candidates!(
    ws::Workspace,
    cand_indices::Vector{Int},
    w_vec::Vector{Int},
    order::Symbol;
    deadline_ns=nothing,
)
    order in (:index, :coercive, :extremal) ||
        throw(ArgumentError("order must be :index, :coercive, or :extremal"))
    # On an expired deadline the candidates stay unordered; the caller stops next.
    (order === :index || length(cand_indices) <= 1 || _expired(deadline_ns)) && return cand_indices
    polled = 0
    s, st = ws._snapshot, ws._state
    n = length(s.labels)
    is_bool = s.domain === QT.BoolDomain
    direction = _direction(s)
    tiers = zeros(Int, n)
    use_float = _can_use_float_spin_heuristic(ws, cand_indices; deadline_ns)
    _expired(deadline_ns) && return cand_indices
    if use_float
        ratios_f = zeros(Float64, n)
        secondary_f = zeros(Float64, n)
        l1_f = zeros(Float64, n)
        if order === :coercive
            @inbounds for i in cand_indices
                polled += 1
                _poll_expired(polled, deadline_ns) && return cand_indices
                abs_h = _canon_zero(abs(_physical_float(st, _spin_field_numerator(ws, i))))
                l1 = 0.0
                for (j, q) in st.adjacency[i]
                    polled += 1
                    _poll_expired(polled, deadline_ns) && return cand_indices
                    (st.fixed[j] == 2 && !iszero(q)) || continue
                    l1 += abs(_float_spin_coupling(ws, q))
                end
                l1 = _canon_zero(l1)
                if l1 == 0.0
                    tiers[i] = abs_h == 0.0 ? 0 : 2
                    ratios_f[i] = abs_h
                else
                    tiers[i] = 1
                    ratios_f[i] = _canon_zero(abs_h / l1)
                end
                secondary_f[i] = abs_h
                l1_f[i] = l1
            end
        else # :extremal
            @inbounds for i in cand_indices
                polled += 1
                _poll_expired(polled, deadline_ns) && return cand_indices
                h_i = _canon_zero(_physical_float(st, _spin_field_numerator(ws, i)))
                s_i = is_bool ? (2 * w_vec[i] - 1) : w_vec[i]
                fav_h = _canon_zero((-direction * s_i) * h_i)
                l1 = 0.0
                eff_h = h_i
                for (j, q) in st.adjacency[i]
                    polled += 1
                    _poll_expired(polled, deadline_ns) && return cand_indices
                    (st.fixed[j] == 2 && !iszero(q)) || continue
                    c_ij = _float_spin_coupling(ws, q)
                    l1 += abs(c_ij)
                    s_j = is_bool ? (2 * w_vec[j] - 1) : w_vec[j]
                    eff_h += c_ij * s_j
                end
                l1 = _canon_zero(l1)
                fav_eff =
                    abs(eff_h) <= 1e-12 * (abs(h_i) + l1) ? 0.0 :
                    _canon_zero((-direction * s_i) * eff_h)
                if l1 == 0.0
                    tiers[i] = fav_h > 0.0 ? 2 : (fav_h == 0.0 ? 0 : -1)
                    ratios_f[i] = fav_h
                else
                    tiers[i] = 1
                    ratios_f[i] = _canon_zero(fav_h / l1)
                end
                secondary_f[i] = fav_eff
            end
        end
        sort!(cand_indices; by = i -> (tiers[i], ratios_f[i], secondary_f[i], l1_f[i], -i), rev = true)
        return cand_indices
    end
    ratios = fill(_Exact(0), n)
    secondary = fill(_Exact(0), n)
    l1_ex = fill(_Exact(0), n)
    if order === :coercive
        @inbounds for i in cand_indices
            polled += 1
            _poll_expired(polled, deadline_ns) && return cand_indices
            abs_h = abs(_spin_field(ws, i))
            l1 = _Exact(0)
            for (j, q) in st.adjacency[i]
                polled += 1
                _poll_expired(polled, deadline_ns) && return cand_indices
                (st.fixed[j] == 2 && !iszero(q)) || continue
                l1 += abs(_spin_coupling(ws, q))
            end
            if iszero(l1)
                tiers[i] = iszero(abs_h) ? 0 : 2
                ratios[i] = abs_h
            else
                tiers[i] = 1
                ratios[i] = abs_h / l1
            end
            secondary[i] = abs_h
            l1_ex[i] = l1
        end
    else # :extremal
        @inbounds for i in cand_indices
            polled += 1
            _poll_expired(polled, deadline_ns) && return cand_indices
            h_i = _spin_field(ws, i)
            s_i = is_bool ? (2 * w_vec[i] - 1) : w_vec[i]
            fav_h = (-direction * s_i) * h_i
            l1 = _Exact(0)
            eff_h = h_i
            for (j, q) in st.adjacency[i]
                polled += 1
                _poll_expired(polled, deadline_ns) && return cand_indices
                (st.fixed[j] == 2 && !iszero(q)) || continue
                c_ij = _spin_coupling(ws, q)
                l1 += abs(c_ij)
                s_j = is_bool ? (2 * w_vec[j] - 1) : w_vec[j]
                eff_h += c_ij * s_j
            end
            fav_eff = (-direction * s_i) * eff_h
            if iszero(l1)
                tiers[i] = fav_h > 0 ? 2 : (iszero(fav_h) ? 0 : -1)
                ratios[i] = fav_h
            else
                tiers[i] = 1
                ratios[i] = fav_h / l1
            end
            secondary[i] = fav_eff
        end
    end
    sort!(cand_indices; by = i -> (tiers[i], ratios[i], secondary[i], l1_ex[i], -i), rev = true)
    return cand_indices
end

"""
    apply_probing!(ws, label, witness=nothing; value=nothing, map=nothing,
                   max_rounds=1, max_trial_fixes=typemax(Int), double_probe=false,
                   max_work=typemax(Int), max_exact_work=typemax(Int), deadline_ns=nothing)

Certify and transactionally commit one probing fixing on `ws` by strictly
refuting the opposite branch (`branch_lower > witness_upper`) against the
verified parent-scope feasible `witness` (an original-order vector, label
dictionary, [`Reconstruction`](@ref), or `nothing` to synthesize
[`coercive_field_witness`](@ref)), or via witness-free two-branch common-implication
probing (`:double_probe`) when `double_probe=true`, recording a [`ProbingStep`](@ref) on
the reversible trail. Interrupted or inconclusive probes leave `ws` at its exact
pre-probe checkpoint. Returns an [`UpdateReport`](@ref).
"""
function apply_probing!(
    ws::Workspace,
    label,
    witness=nothing;
    value=nothing,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    max_rounds=1,
    max_trial_fixes=typemax(Int),
    double_probe::Bool=false,
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    _limits(max_rounds, nothing)
    _limits(max_trial_fixes, nothing)
    map === nothing || _validate_domain_map(ws, map)
    i = _variable(ws, label)
    w_vec = witness === nothing ? _coercive_field_witness_orig(ws; map) : _extract_witness_state(ws, witness, map)
    req_orig = if value === nothing
        nothing
    elseif map === nothing
        _assignment(ws, value)
    else
        _lift_index_value(map, i, _check_domain_scalar(value, map.target_domain))
    end
    st = ws._state
    st.fixed[i] == 2 || return UpdateReport(:already_fixed, 0, 0)
    _direction(ws._snapshot) != 0 || return UpdateReport(:zero_scale, 0, 0)
    deg_i = length(st.adjacency[i])
    deg_i <= max_work || return UpdateReport(:work_limit, 0, 0)
    raw_step, reason, _, visits, _, _ = _probing_witness(
        ws, i, w_vec;
        map=nothing, value=req_orig, max_rounds, max_trial_fixes,
        double_probe=double_probe,
        max_work=max_work - deg_i, max_exact_work, deadline_ns,
        predecessors=st.proof_count, scope_length=length(st.callers),
        _prevalidated_witness=w_vec,
    )
    raw_step === nothing && return UpdateReport(reason, visits, 0)
    rep = _fix!(ws, i, raw_step.value; proof=raw_step, max_work=max_work - visits, deadline_ns)
    return UpdateReport(rep.stop_reason, visits + rep.edge_visits, rep.changed)
end

"""
    probe_variables!(ws, witness=nothing; candidates=nothing, order=:index,
                     map=nothing, max_candidates=typemax(Int), max_rounds=1,
                     max_trial_fixes=typemax(Int), double_probe=false,
                     contract_relations=false, max_fill=typemax(Int),
                     max_work=typemax(Int), max_exact_work=typemax(Int), deadline_ns=nothing)

Run an optional bounded certified probing pass across `candidates` (defaulting to
all currently free variables) using a verified parent-scope feasible `witness`
(or synthesizing [`coercive_field_witness`](@ref) when `witness === nothing`).
Candidate order is controlled by `order in (:index, :coercive, :extremal)`.
Each candidate temporarily conditions on the opposite assignment, propagates
bounded trial dominance, and commits a [`ProbingStep`](@ref) when the trial
branch lower bound strictly refutes the branch against `witness`. When
`double_probe=true` or `contract_relations=true`, unrefuted candidates also compare
both trial branches (`low` and `high`) to commit common unary fixings
(`:double_probe` [`ProbingStep`](@ref)) and/or opposite-branch 2-SAT pair
contractions (`:probing_pair` [`RelationStep`](@ref) respecting `max_fill`).
Cancelled or inconclusive trial probes roll back cleanly to the pre-probe
checkpoint while charging executed work in the returned [`ProbingReport`](@ref).
"""
function probe_variables!(
    ws::Workspace,
    witness=nothing;
    candidates=nothing,
    order::Symbol=:index,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    max_candidates=typemax(Int),
    max_rounds=1,
    max_trial_fixes=typemax(Int),
    double_probe::Bool=false,
    contract_relations::Bool=false,
    max_fill=typemax(Int),
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_candidates, nothing)
    _limits(max_rounds, nothing)
    _limits(max_trial_fixes, nothing)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    max_fill isa Integer && !(max_fill isa Bool) && 0 <= max_fill <= typemax(Int) ||
        throw(ArgumentError("max_fill must be a nonnegative machine-sized integer"))
    order in (:index, :coercive, :extremal) ||
        throw(ArgumentError("order must be :index, :coercive, or :extremal"))
    map === nothing || _validate_domain_map(ws, map)
    w_vec::Union{Nothing,Vector{Int}} = witness === nothing ? _coercive_field_witness_orig(ws; map, deadline_ns) : _extract_witness_state(ws, witness, map)
    s, st = ws._snapshot, ws._state
    cand_indices = if candidates === nothing
        Int[i for i in 1:length(s.labels) if st.fixed[i] == 2]
    else
        seen = Set{Int}()
        out = Int[]
        for lbl in candidates
            idx = _variable(ws, lbl)
            if st.fixed[idx] == 2 && !(idx in seen)
                push!(out, idx)
                push!(seen, idx)
            end
        end
        out
    end
    _order_probing_candidates!(ws, cand_indices, w_vec, order; deadline_ns)
    _direction(s) != 0 || return _probing_report!(ws, :zero_scale, 0, 0, 0, 0, 0; pending=length(cand_indices))
    probed = 0
    visits = 0
    deduced = 0
    fallbacks = 0
    exact = 0
    n_cand = length(cand_indices)
    low_orig = s.domain === QT.BoolDomain ? 0 : -1
    mf = Int(max_fill)
    mr = Int(max_rounds)
    mtf = Int(max_trial_fixes)
    w_energy_ref = Ref{Union{Nothing,_Exact}}(nothing)
    for pos in 1:n_cand
        i = cand_indices[pos]
        st.fixed[i] == 2 || continue
        remaining = count(k -> st.fixed[cand_indices[k]] == 2, pos:n_cand)
        probed < max_candidates ||
            return _probing_report!(ws, :candidate_limit, probed, visits, deduced, fallbacks, exact; pending=remaining)
        _expired(deadline_ns) &&
            return _probing_report!(ws, :deadline, probed, visits, deduced, fallbacks, exact; pending=remaining)
        deg_i = length(st.adjacency[i])
        deg_i <= max_work - visits ||
            return _probing_report!(ws, :work_limit, probed, visits, deduced, fallbacks, exact; pending=remaining)
        probed += 1
        if w_vec !== nothing
            p_step, p_reason, _, p_visits, p_fb, p_exact = _probing_witness(
                ws, i, w_vec;
                map=nothing, max_rounds, max_trial_fixes,
                max_work=max_work - visits - deg_i, max_exact_work=max_exact_work - exact,
                deadline_ns, predecessors=st.proof_count, scope_length=length(st.callers),
                _prevalidated_witness=w_vec,
                _w_energy_ref=w_energy_ref,
            )
            visits += p_visits
            fallbacks += p_fb
            exact += p_exact
            if p_reason in (:deadline, :work_limit, :verification_limit)
                return _probing_report!(ws, p_reason, probed, visits, deduced, fallbacks, exact; pending=remaining)
            end
            if p_step !== nothing
                rep = _fix!(ws, i, p_step.value; proof=p_step, max_work=max_work - visits, deadline_ns)
                visits += rep.edge_visits
                rep.stop_reason === :applied ||
                    return _probing_report!(ws, rep.stop_reason, probed, visits, deduced, fallbacks, exact; pending=remaining)
                deduced += 1
                continue
            end
        end
        if (double_probe || contract_relations) && st.fixed[i] == 2
            ok_low, r_low, _, steps_low, v_low, fb_low, ex_low = _run_trial_dominance_branch!(
                ws, i, low_orig;
                map=nothing, max_rounds=mr, max_trial_fixes=mtf,
                max_work=Int(max_work) - visits, max_exact_work=Int(max_exact_work) - exact,
                deadline_ns=deadline_ns, scope_length=length(st.callers),
            )
            visits += v_low
            fallbacks += fb_low
            exact += ex_low
            if !ok_low
                r_low in (:deadline, :work_limit, :verification_limit) &&
                    return _probing_report!(ws, r_low, probed, visits, deduced, fallbacks, exact; pending=remaining)
                continue
            end
            isempty(steps_low) && continue
            ok_high, r_high, _, steps_high, v_high, fb_high, ex_high = _run_trial_dominance_branch!(
                ws, i, 1;
                map=nothing, max_rounds=mr, max_trial_fixes=mtf,
                max_work=Int(max_work) - visits, max_exact_work=Int(max_exact_work) - exact,
                deadline_ns=deadline_ns, scope_length=length(st.callers),
            )
            visits += v_high
            fallbacks += fb_high
            exact += ex_high
            if !ok_high
                r_high in (:deadline, :work_limit, :verification_limit) &&
                    return _probing_report!(ws, r_high, probed, visits, deduced, fallbacks, exact; pending=remaining)
                continue
            end
            isempty(steps_high) && continue
            high_idx = Dict{Int,Int}(steps_high[k].variable => k for k in eachindex(steps_high))
            branch_dirty = false
            for (k_low, bs_low) in enumerate(steps_low)
                u = bs_low.variable
                (u != i && st.fixed[u] == 2 && st.fixed[i] == 2) || continue
                k_high = get(high_idx, u, 0)
                k_high > 0 || continue
                bs_high = steps_high[k_high]
                if bs_low.value == bs_high.value && double_probe
                    dp_step = if !branch_dirty
                        bsteps_low = Tuple(steps_low[1:k_low])
                        bsteps_high = Tuple(steps_high[1:k_high])
                        M_low = _branch_steps_spin_margin(s.domain, bsteps_low, nothing)
                        M_high = _branch_steps_spin_margin(s.domain, bsteps_high, nothing)
                        ProbingStep(
                            u, bs_low.value, low_orig,
                            deepcopy(M_low), deepcopy(M_high),
                            (), bsteps_low,
                            deepcopy(_physical(st, st.constant)), st.proof_count, :double_probe, length(st.callers), :strong,
                            i, bsteps_high,
                        )
                    else
                        s_dp, r_dp, _, v_dp, fb_dp, ex_dp = _double_probe_witness_for_var(
                            ws, u;
                            map=nothing, req_orig=bs_low.value, max_rounds=mr, max_trial_fixes=mtf,
                            max_work=Int(max_work) - visits, max_exact_work=Int(max_exact_work) - exact,
                            deadline_ns=deadline_ns, predecessors=st.proof_count, scope_length=length(st.callers),
                        )
                        visits += v_dp
                        fallbacks += fb_dp
                        exact += ex_dp
                        if r_dp in (:deadline, :work_limit, :verification_limit)
                            return _probing_report!(ws, r_dp, probed, visits, deduced, fallbacks, exact; pending=remaining)
                        end
                        s_dp
                    end
                    dp_step === nothing && continue
                    rep = _fix!(ws, u, dp_step.value; proof=dp_step, max_work=max_work - visits, deadline_ns)
                    visits += rep.edge_visits
                    rep.stop_reason === :applied ||
                        return _probing_report!(ws, rep.stop_reason, probed, visits, deduced, fallbacks, exact; pending=remaining)
                    deduced += 1
                    branch_dirty = true
                    w_energy_ref[] = nothing
                    if w_vec !== nothing && !_witness_satisfies_trail(ws, w_vec)
                        w_vec = witness === nothing ? _coercive_field_witness_orig(ws; map, deadline_ns) : nothing
                    end
                elseif bs_low.value != bs_high.value && contract_relations
                    _contraction_fill(st, u, i) <= mf || continue
                    orig_σ = (bs_low.value == low_orig && bs_high.value == 1) ? 1 : -1
                    rel_step = if !branch_dirty
                        _build_probing_pair_step_from_branches(
                            ws, u, i, orig_σ, low_orig,
                            Tuple(steps_low[1:k_low]), Tuple(steps_high[1:k_high]),
                        )
                    else
                        s_rel, r_rel, _, v_rel, fb_rel, ex_rel = _probing_relation_witness(
                            ws, u, i;
                            sign=orig_σ, map=nothing, max_rounds=mr, max_trial_fixes=mtf,
                            max_work=Int(max_work) - visits, max_exact_work=Int(max_exact_work) - exact,
                            deadline_ns=deadline_ns, predecessors=st.proof_count, scope_length=length(st.callers),
                        )
                        visits += v_rel
                        fallbacks += fb_rel
                        exact += ex_rel
                        if r_rel in (:deadline, :work_limit, :verification_limit)
                            return _probing_report!(ws, r_rel, probed, visits, deduced, fallbacks, exact; pending=remaining)
                        end
                        s_rel
                    end
                    rel_step === nothing && continue
                    cd, fd, qd = _relation_deltas(ws, u, i, orig_σ)
                    rep_rel = _apply_reduction!(
                        ws, u, Int8(3), rel_step, cd, fd, qd;
                        max_work=max_work - visits, deadline_ns=deadline_ns, precharged_visits=0,
                    )
                    visits += rep_rel.edge_visits
                    rep_rel.stop_reason === :applied ||
                        return _probing_report!(ws, rep_rel.stop_reason, probed, visits, deduced, fallbacks, exact; pending=remaining)
                    deduced += 1
                    branch_dirty = true
                    w_energy_ref[] = nothing
                    if w_vec !== nothing && !_witness_satisfies_trail(ws, w_vec)
                        w_vec = witness === nothing ? _coercive_field_witness_orig(ws; map, deadline_ns) : nothing
                    end
                end
            end
        end
    end
    return _probing_report!(ws, :quiescent, probed, visits, deduced, fallbacks, exact; pending=0)
end

"""
    RoofDualityReport{V,S}

Summary of an optional certified [`apply_roof_duality!`](@ref) pass, recording
`stop_reason`, exact normalized `lower_bound`, scaled model `objective_bound`,
implication-network `max_flow`, `fixed_count`, committed `fixings`,
phase-separated work counters (`graph_work`, `flow_work`, `verification_work`,
`materialization_work`, `edge_visits`, `exact_work`), and optional residual-SCC
2-SAT pair contractions (`contracted_count`, `contractions`).
"""
struct RoofDualityReport{V,S}
    stop_reason::Symbol
    lower_bound::Union{Nothing,_Exact}
    objective_bound::Union{Nothing,_Exact}
    max_flow::Union{Nothing,_Exact}
    fixed_count::Int
    fixings::Vector{Pair{V,S}}
    graph_work::Int
    flow_work::Int
    verification_work::Int
    materialization_work::Int
    edge_visits::Int
    exact_work::Int
    contracted_count::Int
    contractions::Vector{Tuple{V,V,Int}}
end

"""
    apply_roof_duality!(ws; candidates=nothing, map=nothing,
                        contract_scc=false, witness=nothing, max_fill=typemax(Int),
                        max_work=typemax(Int), max_exact_work=typemax(Int), deadline_ns=nothing)

Run an optional certified roof-duality (posiform / implication-network) pass on
`ws`, extracting and transactionally committing strongly persistent variable
assignments in `candidates` (defaulting to all free variables in original order)
as [`RoofDualityStep`](@ref) records on the reversible trail. When
`contract_scc=true`, also extracts and commits 2-SAT pair equivalences from
residual implication-network strongly connected components (`:roof_scc_pair`
[`RelationStep`](@ref) records respecting `max_fill`). SCC contraction adds a residual SCC decomposition, a closedness scan per
SCC and, for each closed residual SCC with K literals, two widest-path
passes of O(K²) exact comparisons; verification replays a batch with the
same per-SCC passes, and witness-backed contractions also re-validate
their witness state per step. `deadline_ns` is polled at least every 1,024
iterations of the extraction, closedness, widest-path, decomposition and
batch-verification loops; the only unpolled steps are two O(k log k) sorts
(an SCC's literals and the final contraction order), each followed by a
deadline check. `max_work` counts the SCC decomposition, widest-path and
commit work but not the closedness scan. If committing
the batch is interrupted by `max_work` or `deadline_ns`, the pass rolls back cleanly
to the pre-pass checkpoint.
"""
function apply_roof_duality!(
    ws::Workspace;
    candidates=nothing,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    contract_scc::Bool=false,
    witness=nothing,
    max_fill=typemax(Int),
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    max_fill isa Integer && !(max_fill isa Bool) && 0 <= max_fill <= typemax(Int) ||
        throw(ArgumentError("max_fill must be a nonnegative machine-sized integer"))
    map === nothing || _validate_domain_map(ws, map)
    w_init = witness === nothing ? nothing : _extract_witness_state(ws, witness, map)
    s = ws._snapshot
    V = s.label_type
    S = s.state_type
    cand_indices = _resolve_roof_candidates(ws, candidates)
    batch_pairs, flow_edges, L_roof, obj_bound, total_flow,
        stop, _, graph_work, flow_work, ver_work, total_visits, exact_work, net, R_S, R_T = _roof_duality_pass(
        ws, cand_indices;
        max_work=Int(max_work), max_exact_work=Int(max_exact_work), deadline_ns=deadline_ns,
    )
    if isempty(batch_pairs) && (!contract_scc || net === nothing)
        return RoofDualityReport{V,S}(
            stop, L_roof, obj_bound, total_flow, 0, Pair{V,S}[],
            graph_work, flow_work, ver_work, 0, total_visits, exact_work,
            0, Tuple{V,V,Int}[],
        )
    end
    ok_c, r_c, _, contractions_orig, mat_visits, extra_gw, extra_fw, extra_vw, extra_ex, fill_skipped = _commit_roof_duality_pass!(
        ws, batch_pairs, flow_edges, L_roof, total_flow,
        map, Int(max_work) - total_visits, deadline_ns;
        contract_scc=contract_scc, cand_indices=cand_indices, net=net, R_S=R_S, R_T=R_T,
        witness=witness, _prevalidated_witness=w_init, has_explicit_witness=(witness !== nothing),
        max_fill=Int(max_fill), max_exact_work=Int(max_exact_work) - exact_work,
    )
    graph_work += extra_gw
    flow_work += extra_fw
    ver_work += extra_vw
    exact_work += extra_ex
    total_visits += extra_gw + extra_fw + extra_vw
    if !ok_c
        return RoofDualityReport{V,S}(
            r_c, L_roof, obj_bound, total_flow, 0, Pair{V,S}[],
            graph_work, flow_work, ver_work, mat_visits, total_visits + mat_visits, exact_work,
            0, Tuple{V,V,Int}[],
        )
    end
    fixings = Pair{V,S}[
        deepcopy(s.labels[u]) => S(map === nothing ? orig_val : _map_index_value(map, u, orig_val))
        for (u, orig_val) in batch_pairs
    ]
    contractions = Tuple{V,V,Int}[
        (
            deepcopy(s.labels[u]),
            deepcopy(s.labels[v]),
            map === nothing ? orig_σ : (map.gauge[u] * map.gauge[v] * orig_σ),
        )
        for (u, v, orig_σ) in contractions_orig
    ]
    final_stop = (!isempty(fixings) || !isempty(contractions)) ? :applied : (fill_skipped ? :fill_limit : stop)
    return RoofDualityReport{V,S}(
        final_stop, L_roof, obj_bound, total_flow, length(fixings), fixings,
        graph_work, flow_work, ver_work, mat_visits, total_visits + mat_visits, exact_work,
        length(contractions), contractions,
    )
end

"""
    SubmodularCutReport{V,S}

Summary of an optional certified gauge-submodular component cut pass run by
[`apply_submodular_cut!`](@ref). Retains `stop_reason` (`:applied`,
`:no_persistency`, `:frustrated_cycle`, `:boundary_coupled`, `:already_fixed`,
`:zero_scale`, `:work_limit`, `:verification_limit`, or `:deadline`),
`recognized_components`, `solved_components`, exact normalized `component_opt`,
`max_flow`, `fixed_count`, committed `fixings::Vector{Pair{V,S}}`, and
phase-separated work counters (`recognition_work`, `graph_work`, `flow_work`,
`verification_work`, `materialization_work`, `edge_visits`, `exact_work`).
"""
struct SubmodularCutReport{V,S}
    stop_reason::Symbol
    recognized_components::Int
    solved_components::Int
    component_opt::Union{Nothing,_Exact}
    max_flow::Union{Nothing,_Exact}
    fixed_count::Int
    fixings::Vector{Pair{V,S}}
    recognition_work::Int
    graph_work::Int
    flow_work::Int
    verification_work::Int
    materialization_work::Int
    edge_visits::Int
    exact_work::Int
end

"""
    apply_submodular_cut!(ws; component=nothing, map=nothing, allow_weak=false,
                          tie_break=:low, max_work=typemax(Int),
                          max_exact_work=typemax(Int), deadline_ns=nothing)
    apply_submodular_cut!(ws, component; map=nothing, allow_weak=false,
                          tie_break=:low, max_work=typemax(Int),
                          max_exact_work=typemax(Int), deadline_ns=nothing)

Recognize one or all gauge-submodular residual components in `ws`, solve each via
a direct ``(|C| + 2)``-vertex exact ``s``-``t`` min-cut, and transactionally
commit the resulting strong (`allow_weak=false`, default) or full minimum-cut
(`allow_weak=true`, selected via `tie_break`) variable assignments as
[`SubmodularCutStep`](@ref) records on the reversible trail. If committing the
batch is interrupted by `max_work` or `deadline_ns`, the pass rolls back cleanly
to the pre-pass checkpoint. Returns a [`SubmodularCutReport`](@ref).
"""
function apply_submodular_cut!(
    ws::Workspace;
    component=nothing,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    allow_weak::Bool=false,
    tie_break::Symbol=:low,
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    component !== nothing && return apply_submodular_cut!(
        ws, component;
        map=map, allow_weak=allow_weak, tie_break=tie_break,
        max_work=max_work, max_exact_work=max_exact_work, deadline_ns=deadline_ns,
    )
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    map === nothing || _validate_domain_map(ws, map)
    tie_break in (:low, :high, :source, :sink) ||
        throw(ArgumentError("tie_break must be :low, :high, :source, or :sink"))
    s = ws._snapshot
    st = ws._state
    V = s.label_type
    S = s.state_type
    direction = _direction(s)
    if direction == 0
        return SubmodularCutReport{V,S}(
            :zero_scale, 0, 0, nothing, nothing, 0, Pair{V,S}[],
            0, 0, 0, 0, 0, 0, 0,
        )
    end
    comps, rec_stop, rec_work = recognize_submodular_components(
        ws; max_work=max_work, deadline_ns=deadline_ns,
    )
    if rec_stop in (:deadline, :work_limit)
        return SubmodularCutReport{V,S}(
            rec_stop, 0, 0, nothing, nothing, 0, Pair{V,S}[],
            rec_work, 0, 0, 0, 0, rec_work, 0,
        )
    end
    submod_comps = SubmodularComponent{V}[c for c in comps if c.is_submodular]
    n_rec = length(submod_comps)
    if isempty(submod_comps)
        stop = isempty(comps) ? :no_persistency : :frustrated_cycle
        return SubmodularCutReport{V,S}(
            stop, 0, 0, nothing, nothing, 0, Pair{V,S}[],
            rec_work, 0, 0, 0, 0, rec_work, 0,
        )
    end
    total_graph_work = 0
    total_flow_work = 0
    total_ver_work = 0
    total_visits = rec_work
    total_exact_work = 0
    total_comp_opt = _Exact(0)
    total_max_flow = _Exact(0)
    n_solved = 0
    all_batch_pairs = Pair{Int,Int}[]
    component_batches = Tuple{
        Vector{Int},Vector{Int},_Exact,_Exact,
        Tuple{Vararg{Tuple{Int,Int,_Exact}}},Vector{Pair{Int,Int}},Vector{Symbol},
    }[]
    for c in submod_comps
        batch_pairs, batch_pers, _, gauge_vec,
            flow_edges, comp_opt, c_flow,
            stop, _, _, g_work, f_work, v_work, c_visits, c_exact = _submodular_cut_component_pass(
            ws, c.indices;
            map=map, allow_weak=allow_weak, tie_break=tie_break,
            pre_rec=c,
            max_work=max_work - total_visits,
            max_exact_work=max_exact_work - total_exact_work,
            deadline_ns=deadline_ns,
        )
        total_graph_work += g_work
        total_flow_work += f_work
        total_ver_work += v_work
        total_visits += c_visits
        total_exact_work += c_exact
        if stop in (:deadline, :work_limit, :verification_limit)
            return SubmodularCutReport{V,S}(
                stop, n_rec, n_solved, nothing, nothing, 0, Pair{V,S}[],
                rec_work, total_graph_work, total_flow_work, total_ver_work, 0, total_visits, total_exact_work,
            )
        end
        n_solved += 1
        total_comp_opt += comp_opt
        total_max_flow += c_flow
        if !isempty(batch_pairs)
            append!(all_batch_pairs, batch_pairs)
            push!(
                component_batches,
                (c.indices, gauge_vec, comp_opt, c_flow, flow_edges, batch_pairs, batch_pers),
            )
        end
    end
    if isempty(all_batch_pairs)
        return SubmodularCutReport{V,S}(
            :no_persistency, n_rec, n_solved, total_comp_opt, total_max_flow, 0, Pair{V,S}[],
            rec_work, total_graph_work, total_flow_work, total_ver_work, 0, total_visits, total_exact_work,
        )
    end
    scope_len = length(st.callers)
    base_preds = st.proof_count
    cp = checkpoint(ws)
    saved_star_hint = st.star_hint
    saved_rel_hint = st.rel_hint
    mat_visits = 0
    step_offset = 0
    for (comp_indices, gauge_vec, comp_opt, c_flow, flow_edges, batch_pairs, batch_pers) in component_batches
        comp_tuple = Tuple(comp_indices)
        gauge_tuple = Tuple(gauge_vec)
        batch_tuple = Tuple(batch_pairs)
        for (r, (u, orig_val)) in enumerate(batch_pairs)
            if _expired(deadline_ns)
                rollback!(ws, cp)
                st.star_hint = saved_star_hint
                st.rel_hint = saved_rel_hint
                return SubmodularCutReport{V,S}(
                    :deadline, n_rec, n_solved, total_comp_opt, total_max_flow, 0, Pair{V,S}[],
                    rec_work, total_graph_work, total_flow_work, total_ver_work,
                    mat_visits, total_visits + mat_visits, total_exact_work,
                )
            end
            c_before = deepcopy(_physical(st, st.constant))
            step_r = SubmodularCutStep(
                u, orig_val,
                comp_tuple, gauge_tuple,
                deepcopy(comp_opt), deepcopy(c_flow),
                flow_edges, batch_tuple, r,
                c_before, base_preds + step_offset,
                :exact, scope_len, batch_pers[r],
            )
            step_offset += 1
            rep = _fix!(
                ws, u, orig_val;
                proof=step_r, max_work=max_work - total_visits - mat_visits, deadline_ns=deadline_ns,
            )
            mat_visits += rep.edge_visits
            if rep.stop_reason !== :applied
                rollback!(ws, cp)
                st.star_hint = saved_star_hint
                st.rel_hint = saved_rel_hint
                return SubmodularCutReport{V,S}(
                    rep.stop_reason, n_rec, n_solved, total_comp_opt, total_max_flow, 0, Pair{V,S}[],
                    rec_work, total_graph_work, total_flow_work, total_ver_work,
                    mat_visits, total_visits + mat_visits, total_exact_work,
                )
            end
        end
    end
    fixings = Pair{V,S}[
        deepcopy(s.labels[u]) => S(map === nothing ? orig_val : _map_index_value(map, u, orig_val))
        for (u, orig_val) in all_batch_pairs
    ]
    return SubmodularCutReport{V,S}(
        :applied, n_rec, n_solved, total_comp_opt, total_max_flow, length(fixings), fixings,
        rec_work, total_graph_work, total_flow_work, total_ver_work,
        mat_visits, total_visits + mat_visits, total_exact_work,
    )
end

function apply_submodular_cut!(
    ws::Workspace,
    component;
    map::Union{Nothing,DomainGaugeMap}=nothing,
    allow_weak::Bool=false,
    tie_break::Symbol=:low,
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    map === nothing || _validate_domain_map(ws, map)
    tie_break in (:low, :high, :source, :sink) ||
        throw(ArgumentError("tie_break must be :low, :high, :source, or :sink"))
    s = ws._snapshot
    st = ws._state
    V = s.label_type
    S = s.state_type
    comp_indices = Int[]
    candidate_index = nothing
    init_rec_work = 0
    if component isa SubmodularComponent
        seen = Set{Int}()
        for lbl in component.variables
            u = _variable(ws, lbl)
            if !(u in seen)
                push!(comp_indices, u)
                push!(seen, u)
            end
        end
        isempty(comp_indices) && throw(ArgumentError("component must contain at least one variable"))
        sort!(comp_indices)
    elseif !(component isa Union{AbstractVector,AbstractSet}) && haskey(st.labels, component)
        i = _variable(ws, component)
        candidate_index = i
        if st.fixed[i] != 2
            return SubmodularCutReport{V,S}(
                :already_fixed, 0, 0, nothing, nothing, 0, Pair{V,S}[],
                0, 0, 0, 0, 0, 0, 0,
            )
        end
        if _direction(s) == 0
            return SubmodularCutReport{V,S}(
                :zero_scale, 0, 0, nothing, nothing, 0, Pair{V,S}[],
                0, 0, 0, 0, 0, 0, 0,
            )
        end
        comp_indices, conn_reason, conn_work = _connected_active_component(
            ws, i; max_work=max_work, deadline_ns=deadline_ns,
        )
        init_rec_work = conn_work
        if conn_reason !== :ok
            return SubmodularCutReport{V,S}(
                conn_reason, 0, 0, nothing, nothing, 0, Pair{V,S}[],
                init_rec_work, 0, 0, 0, 0, init_rec_work, 0,
            )
        end
    else
        seen = Set{Int}()
        for lbl in component
            u = _variable(ws, lbl)
            if !(u in seen)
                push!(comp_indices, u)
                push!(seen, u)
            end
        end
        isempty(comp_indices) && throw(ArgumentError("component must contain at least one variable"))
        sort!(comp_indices)
    end
    batch_pairs, batch_pers, _, gauge_vec,
        flow_edges, comp_opt, total_flow,
        stop, _, rec_work, graph_work, flow_work, ver_work, total_visits, exact_work = _submodular_cut_component_pass(
        ws, comp_indices;
        map=map, allow_weak=allow_weak, tie_break=tie_break,
        candidate_index=candidate_index,
        max_work=max_work - init_rec_work, max_exact_work=max_exact_work, deadline_ns=deadline_ns,
    )
    rec_work += init_rec_work
    total_visits += init_rec_work
    n_rec = isempty(gauge_vec) ? 0 : 1
    n_solved = comp_opt === nothing ? 0 : 1
    if isempty(batch_pairs)
        return SubmodularCutReport{V,S}(
            stop, n_rec, n_solved, comp_opt, total_flow, 0, Pair{V,S}[],
            rec_work, graph_work, flow_work, ver_work, 0, total_visits, exact_work,
        )
    end
    scope_len = length(st.callers)
    base_preds = st.proof_count
    comp_tuple = Tuple(comp_indices)
    gauge_tuple = Tuple(gauge_vec)
    batch_tuple = Tuple(batch_pairs)
    cp = checkpoint(ws)
    saved_star_hint = st.star_hint
    saved_rel_hint = st.rel_hint
    mat_visits = 0
    for (r, (u, orig_val)) in enumerate(batch_pairs)
        if _expired(deadline_ns)
            rollback!(ws, cp)
            st.star_hint = saved_star_hint
            st.rel_hint = saved_rel_hint
            return SubmodularCutReport{V,S}(
                :deadline, n_rec, n_solved, comp_opt, total_flow, 0, Pair{V,S}[],
                rec_work, graph_work, flow_work, ver_work, mat_visits, total_visits + mat_visits, exact_work,
            )
        end
        c_before = deepcopy(_physical(st, st.constant))
        step_r = SubmodularCutStep(
            u, orig_val,
            comp_tuple, gauge_tuple,
            deepcopy(comp_opt), deepcopy(total_flow),
            flow_edges, batch_tuple, r,
            c_before, base_preds + r - 1,
            :exact, scope_len, batch_pers[r],
        )
        rep = _fix!(ws, u, orig_val; proof=step_r, max_work=max_work - total_visits - mat_visits, deadline_ns=deadline_ns)
        mat_visits += rep.edge_visits
        if rep.stop_reason !== :applied
            rollback!(ws, cp)
            st.star_hint = saved_star_hint
            st.rel_hint = saved_rel_hint
            return SubmodularCutReport{V,S}(
                rep.stop_reason, n_rec, n_solved, comp_opt, total_flow, 0, Pair{V,S}[],
                rec_work, graph_work, flow_work, ver_work, mat_visits, total_visits + mat_visits, exact_work,
            )
        end
    end
    fixings = Pair{V,S}[
        deepcopy(s.labels[u]) => S(map === nothing ? orig_val : _map_index_value(map, u, orig_val))
        for (u, orig_val) in batch_pairs
    ]
    return SubmodularCutReport{V,S}(
        :applied, n_rec, n_solved, comp_opt, total_flow, length(fixings), fixings,
        rec_work, graph_work, flow_work, ver_work, mat_visits, total_visits + mat_visits, exact_work,
    )
end

"""
    MaxCutReport{V,S}

Report returned by [`apply_maxcut!`](@ref), recording `generation`, `checkpoint`,
`stop_reason` (`:applied`, `:quiescent`, `:not_strict`, `:no_persistency`,
`:already_fixed`, `:zero_scale`, `:fill_limit`, `:deduction_limit`,
`:work_limit`, `:verification_limit`, `:deadline`, or `:optional_pass_disabled`),
examined `candidates`, total committed `deductions`, `unary_fixings`,
`pair_contractions`, `edge_deductions` (`:maxcut_edge`), `triangle_deductions`
(`:maxcut_triangle`), total `triangles_used`, introduced `fill_edges`,
`initial_reference_degree`, `residual_reference_degree`, committed `fixings`,
committed `contractions` `(eliminated, representative, sign)`, and phase-separated
work counters (`graph_work`, `triangle_work`, `materialization_work`,
`edge_visits`, `exact_work`).
"""
struct MaxCutReport{V,S}
    generation::Generation
    checkpoint::Checkpoint
    stop_reason::Symbol
    candidates::Int
    deductions::Int
    unary_fixings::Int
    pair_contractions::Int
    edge_deductions::Int
    triangle_deductions::Int
    triangles_used::Int
    fill_edges::Int
    initial_reference_degree::Int
    residual_reference_degree::Int
    fixings::Vector{Pair{V,S}}
    contractions::Vector{Tuple{V,V,Int}}
    graph_work::Int
    triangle_work::Int
    materialization_work::Int
    edge_visits::Int
    exact_work::Int
end
generation(r::MaxCutReport) = r.generation

"""
    apply_maxcut!(ws, label; value=nothing, map=nothing, allow_weak=false,
                  max_triangles=typemax(Int), max_work=typemax(Int),
                  max_exact_work=typemax(Int), deadline_ns=nothing)
    apply_maxcut!(ws, eliminated, representative; sign=nothing, map=nothing,
                  allow_weak=false, max_triangles=typemax(Int),
                  max_fill=typemax(Int), max_work=typemax(Int),
                  max_exact_work=typemax(Int), deadline_ns=nothing)
    apply_maxcut!(ws; candidates=nothing, map=nothing, allow_weak=false,
                  enable_unary=true, enable_pairs=true,
                  max_triangles=typemax(Int), max_fill=typemax(Int),
                  max_deductions=typemax(Int), max_work=typemax(Int),
                  max_exact_work=typemax(Int), deadline_ns=nothing)

Certify and transactionally commit weighted Max-Cut edge and triangle reductions
on the active residual Max-Cut graph ``G_{\\text{MC}} = (\\{0\\} \\cup F, E_{\\text{cut}}, w)``,
recording [`MaxCutStep`](@ref) proof records on the reversible trail and returning
a [`MaxCutReport`](@ref).
"""
function apply_maxcut!(
    ws::Workspace,
    label;
    value=nothing,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    allow_weak::Bool=false,
    max_triangles=typemax(Int),
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    map === nothing || _validate_domain_map(ws, map)
    u = _variable(ws, label)
    s, st = ws._snapshot, ws._state
    V, S = s.label_type, s.state_type
    init_ref_deg = _reference_degree(ws)
    raw_step, reason, method, _, tris_used, g_work, t_work, ex_work = _maxcut_witness(
        ws, u, 0;
        value=value, map=map, allow_weak=allow_weak, max_triangles=max_triangles,
        max_work=max_work, max_exact_work=max_exact_work, deadline_ns=deadline_ns,
        predecessors=st.proof_count, scope_length=length(st.callers),
    )
    visits = g_work + t_work
    if raw_step === nothing
        return MaxCutReport{V,S}(
            generation(ws), checkpoint(ws), reason, 1, 0, 0, 0, 0, 0, 0, 0,
            init_ref_deg, init_ref_deg, Pair{V,S}[], Tuple{V,V,Int}[],
            g_work, t_work, 0, visits, ex_work,
        )
    end
    step = map === nothing ? raw_step :
        MaxCutStep(
            u, 0, raw_step.anchor, raw_step.orig_sign, raw_step.orig_sign, raw_step.value,
            deepcopy(raw_step.margin), deepcopy(raw_step.direct_weight),
            deepcopy(raw_step.non_triangle_slack), deepcopy(raw_step.triangles),
            deepcopy(_physical(st, st.constant)), raw_step.predecessors, raw_step.method,
            raw_step.scope_length, raw_step.persistency,
        )
    rep = _fix!(ws, u, step.value; proof=step, max_work=max_work - visits, deadline_ns=deadline_ns)
    mat_work = rep.edge_visits
    tot_visits = visits + mat_work
    res_ref_deg = _reference_degree(ws)
    if rep.stop_reason !== :applied
        return MaxCutReport{V,S}(
            generation(ws), checkpoint(ws), rep.stop_reason, 1, 0, 0, 0, 0, 0, 0, 0,
            init_ref_deg, res_ref_deg, Pair{V,S}[], Tuple{V,V,Int}[],
            g_work, t_work, mat_work, tot_visits, ex_work,
        )
    end
    mapped_val = S(map === nothing ? step.value : _map_index_value(map, u, step.value))
    fixings = Pair{V,S}[deepcopy(s.labels[u]) => mapped_val]
    is_edge = method === :maxcut_edge ? 1 : 0
    return MaxCutReport{V,S}(
        generation(ws), checkpoint(ws), :applied, 1, 1, 1, 0, is_edge, 1 - is_edge,
        tris_used, 0, init_ref_deg, res_ref_deg, fixings, Tuple{V,V,Int}[],
        g_work, t_work, mat_work, tot_visits, ex_work,
    )
end

function apply_maxcut!(
    ws::Workspace,
    eliminated,
    representative;
    sign::Union{Nothing,Int}=nothing,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    allow_weak::Bool=false,
    max_triangles=typemax(Int),
    max_fill=typemax(Int),
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    max_fill isa Integer && !(max_fill isa Bool) && 0 <= max_fill <= typemax(Int) ||
        throw(ArgumentError("max_fill must be a nonnegative machine-sized integer"))
    map === nothing || _validate_domain_map(ws, map)
    u = _variable(ws, eliminated)
    v = _variable(ws, representative)
    u != v || throw(ArgumentError("Max-Cut pair relation requires two distinct variables"))
    s, st = ws._snapshot, ws._state
    V, S = s.label_type, s.state_type
    init_ref_deg = _reference_degree(ws)
    if !(st.fixed[u] == 2 && st.fixed[v] == 2)
        return MaxCutReport{V,S}(
            generation(ws), checkpoint(ws), :already_fixed, 1, 0, 0, 0, 0, 0, 0, 0,
            init_ref_deg, init_ref_deg, Pair{V,S}[], Tuple{V,V,Int}[],
            0, 0, 0, 0, 0,
        )
    end
    f_uv = _contraction_fill(st, u, v)
    if f_uv > Int(max_fill)
        return MaxCutReport{V,S}(
            generation(ws), checkpoint(ws), :fill_limit, 1, 0, 0, 0, 0, 0, 0, 0,
            init_ref_deg, init_ref_deg, Pair{V,S}[], Tuple{V,V,Int}[],
            0, 0, 0, 0, 0,
        )
    end
    raw_step, reason, method, _, tris_used, g_work, t_work, ex_work = _maxcut_witness(
        ws, u, v;
        sign=sign, map=map, allow_weak=allow_weak, max_triangles=max_triangles,
        max_work=max_work, max_exact_work=max_exact_work, deadline_ns=deadline_ns,
        predecessors=st.proof_count, scope_length=length(st.callers),
    )
    visits = g_work + t_work
    if raw_step === nothing
        return MaxCutReport{V,S}(
            generation(ws), checkpoint(ws), reason, 1, 0, 0, 0, 0, 0, 0, 0,
            init_ref_deg, init_ref_deg, Pair{V,S}[], Tuple{V,V,Int}[],
            g_work, t_work, 0, visits, ex_work,
        )
    end
    step = map === nothing ? raw_step :
        MaxCutStep(
            u, v, raw_step.anchor, raw_step.orig_sign, raw_step.orig_sign, 0,
            deepcopy(raw_step.margin), deepcopy(raw_step.direct_weight),
            deepcopy(raw_step.non_triangle_slack), deepcopy(raw_step.triangles),
            deepcopy(_physical(st, st.constant)), raw_step.predecessors, raw_step.method,
            raw_step.scope_length, raw_step.persistency,
        )
    const_delta, field_deltas, quad_deltas = _relation_deltas(ws, u, v, step.orig_sign)
    rep = _apply_reduction!(
        ws, u, Int8(3), step, const_delta, field_deltas, quad_deltas;
        max_work=max_work - visits, deadline_ns=deadline_ns, precharged_visits=0,
    )
    mat_work = rep.edge_visits
    tot_visits = visits + mat_work
    res_ref_deg = _reference_degree(ws)
    if rep.stop_reason !== :applied
        return MaxCutReport{V,S}(
            generation(ws), checkpoint(ws), rep.stop_reason, 1, 0, 0, 0, 0, 0, 0, 0,
            init_ref_deg, res_ref_deg, Pair{V,S}[], Tuple{V,V,Int}[],
            g_work, t_work, mat_work, tot_visits, ex_work,
        )
    end
    contractions = Tuple{V,V,Int}[(deepcopy(s.labels[u]), deepcopy(s.labels[v]), raw_step.sign)]
    is_edge = method === :maxcut_edge ? 1 : 0
    return MaxCutReport{V,S}(
        generation(ws), checkpoint(ws), :applied, 1, 1, 0, 1, is_edge, 1 - is_edge,
        tris_used, f_uv, init_ref_deg, res_ref_deg, Pair{V,S}[], contractions,
        g_work, t_work, mat_work, tot_visits, ex_work,
    )
end

function _mc_compute_sweep_bounds!(
    W_lo::Vector{Float64},
    M_hi::Vector{Float64},
    G_hi::Vector{Float64},
    H_hi::Vector{Float64},
    ws::Workspace,
    mt::Int,
    max_work::Int,
    max_exact_work::Int,
    deadline_ns,
)
    s, st = ws._snapshot, ws._state
    (st.lower !== nothing && st.upper !== nothing) || return (false, :no_bounds, 0, 0)
    n = length(s.labels)
    is_spin_dom = s.domain === QT.SpinDomain
    scale_inv = is_spin_dom ? 1.0 : 0.25
    tot_scale = is_spin_dom ? 0.5 : 0.25
    W0_lo = 0.0
    M0_hi = 0.0
    gw = 0
    exw = 0
    @inbounds for x in 1:n
        _expired(deadline_ns) && return (false, :deadline, gw, exw)
        if st.fixed[x] != 2
            W_lo[x] = Inf
            M_hi[x] = 0.0
            G_hi[x] = 0.0
            H_hi[x] = 0.0
            continue
        end
        exw < max_exact_work || return (false, :verification_limit, gw, exw)
        exw += 1
        hx_raw = _spin_field(ws, x)
        hx_lo, hx_hi = _enclose(hx_raw)
        hx_abs_lo = (hx_lo <= 0.0 && hx_hi >= 0.0) ? 0.0 : min(abs(hx_lo), abs(hx_hi))
        hx_abs_hi = max(abs(hx_lo), abs(hx_hi))
        H_hi[x] = hx_abs_hi
        W0_lo = _prevfloat_finite(W0_lo + hx_abs_lo)
        M0_hi = _max_nan(M0_hi, hx_abs_hi)
        up_lo, _ = _enclose_physical(st, st.upper[x])
        _, lo_hi = _enclose_physical(st, st.lower[x])
        edge_lo = _prevfloat_finite(tot_scale * _prevfloat_finite(up_lo - lo_hi))
        W_lo[x] = _prevfloat_finite(edge_lo + hx_abs_lo)
        if mt == 0
            M_hi[x] = 0.0
            G_hi[x] = 0.0
            continue
        end
        mx = hx_abs_hi
        for (w, q) in st.adjacency[x]
            q = _physical(st, q)
            _expired(deadline_ns) && return (false, :deadline, gw, exw)
            gw < max_work || return (false, :work_limit, gw, exw)
            gw += 1
            (st.fixed[w] == 2 && !iszero(q)) || continue
            exw < max_exact_work || return (false, :verification_limit, gw, exw)
            exw += 1
            q_lo, q_hi = _enclose(q)
            j_hi = _nextfloat_finite(scale_inv * max(abs(q_lo), abs(q_hi)))
            mx = _max_nan(mx, j_hi)
        end
        M_hi[x] = mx
    end
    mt == 0 && return (true, :ok, gw, exw)
    @inbounds for x in 1:n
        _expired(deadline_ns) && return (false, :deadline, gw, exw)
        st.fixed[x] == 2 || continue
        g_sum = 0.0
        if !(H_hi[x] <= 0.0)
            two_jac = _nextfloat_finite(2.0 * H_hi[x])
            cand_g = _nextfloat_finite(_nextfloat_finite(two_jac + _nextfloat_finite(2.0 * M0_hi)) - W0_lo)
            if !(cand_g <= 0.0)
                g_sum = _nextfloat_finite(g_sum + _min_nan(two_jac, cand_g))
            end
        end
        for (c, q) in st.adjacency[x]
            q = _physical(st, q)
            _expired(deadline_ns) && return (false, :deadline, gw, exw)
            gw < max_work || return (false, :work_limit, gw, exw)
            gw += 1
            (st.fixed[c] == 2 && !iszero(q)) || continue
            exw < max_exact_work || return (false, :verification_limit, gw, exw)
            exw += 1
            q_lo, q_hi = _enclose(q)
            j_ac_hi = _nextfloat_finite(scale_inv * max(abs(q_lo), abs(q_hi)))
            two_jac = _nextfloat_finite(2.0 * j_ac_hi)
            cand_g = _nextfloat_finite(_nextfloat_finite(two_jac + _nextfloat_finite(2.0 * M_hi[c])) - W_lo[c])
            if !(cand_g <= 0.0)
                g_sum = _nextfloat_finite(g_sum + _min_nan(two_jac, cand_g))
            end
        end
        G_hi[x] = g_sum
    end
    return (true, :ok, gw, exw)
end

function _mc_try_refresh_bounds!(
    W_lo::Vector{Float64},
    M_hi::Vector{Float64},
    G_hi::Vector{Float64},
    H_hi::Vector{Float64},
    ws::Workspace,
    mt::Int,
    n_cands::Int,
    rem_w::Int,
    rem_ex::Int,
    deadline_ns,
)
    st = ws._state
    (st.lower !== nothing && st.upper !== nothing && n_cands >= 16) ||
        return (false, :skipped, 0, 0)
    n_vars = length(W_lo)
    est_gw = mt > 0 ? 4 * st.active_edges : 0
    est_ex = mt > 0 ? (2 * n_vars + 4 * st.active_edges) : n_vars
    (rem_w >= 2 * max(est_gw, 1) && rem_ex >= 2 * max(est_ex, 1)) ||
        return (false, :skipped, 0, 0)
    return _mc_compute_sweep_bounds!(
        W_lo, M_hi, G_hi, H_hi, ws, mt, rem_w ÷ 2, rem_ex ÷ 2, deadline_ns,
    )
end

function apply_maxcut!(
    ws::Workspace;
    candidates=nothing,
    map::Union{Nothing,DomainGaugeMap}=nothing,
    allow_weak::Bool=false,
    enable_unary::Bool=true,
    enable_pairs::Bool=true,
    max_triangles=typemax(Int),
    max_fill=typemax(Int),
    max_deductions=typemax(Int),
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    _limits(max_deductions, deadline_ns)
    max_triangles isa Integer && !(max_triangles isa Bool) && 0 <= max_triangles <= typemax(Int) ||
        throw(ArgumentError("max_triangles must be a nonnegative machine-sized integer"))
    max_fill isa Integer && !(max_fill isa Bool) && 0 <= max_fill <= typemax(Int) ||
        throw(ArgumentError("max_fill must be a nonnegative machine-sized integer"))
    map === nothing || _validate_domain_map(ws, map)
    s, st = ws._snapshot, ws._state
    V, S = s.label_type, s.state_type
    cand_indices = _resolve_roof_candidates(ws, candidates)
    init_ref_deg = _reference_degree(ws)
    if !enable_unary && !enable_pairs
        return MaxCutReport{V,S}(
            generation(ws), checkpoint(ws), :optional_pass_disabled, 0, 0, 0, 0, 0, 0, 0, 0,
            init_ref_deg, init_ref_deg, Pair{V,S}[], Tuple{V,V,Int}[],
            0, 0, 0, 0, 0,
        )
    end
    if _direction(s) == 0
        return MaxCutReport{V,S}(
            generation(ws), checkpoint(ws), :zero_scale, 0, 0, 0, 0, 0, 0, 0, 0,
            init_ref_deg, init_ref_deg, Pair{V,S}[], Tuple{V,V,Int}[],
            0, 0, 0, 0, 0,
        )
    end
    mf = Int(max_fill)
    mt = Int(max_triangles)
    cand_count = 0
    ded_count = 0
    unary_count = 0
    pair_count = 0
    edge_count = 0
    tri_count = 0
    tris_total = 0
    fill_total = 0
    g_work_tot = 0
    t_work_tot = 0
    mat_work_tot = 0
    ex_work_tot = 0
    fixings = Pair{V,S}[]
    contractions = Tuple{V,V,Int}[]
    fill_skipped = false

    function finish(reason)
        tot_visits = g_work_tot + t_work_tot + mat_work_tot
        st.total_candidates += cand_count
        st.total_edges += tot_visits
        st.total_exact += ex_work_tot
        return MaxCutReport{V,S}(
            generation(ws), checkpoint(ws), reason,
            cand_count, ded_count, unary_count, pair_count, edge_count, tri_count,
            tris_total, fill_total, init_ref_deg, _reference_degree(ws),
            fixings, contractions,
            g_work_tot, t_work_tot, mat_work_tot, tot_visits, ex_work_tot,
        )
    end

    w0_cache = Ref{Union{Nothing,_Exact}}(nothing)
    tested_pairs = Set{Tuple{Int,Int}}()
    n_vars = length(s.labels)
    n_cands = length(cand_indices)
    W_lo = Vector{Float64}(undef, n_vars)
    M_hi = Vector{Float64}(undef, n_vars)
    G_hi = Vector{Float64}(undef, n_vars)
    H_hi = Vector{Float64}(undef, n_vars)
    scale_inv = s.domain === QT.SpinDomain ? 1.0 : 0.25
    while true
        changed_in_sweep = false
        empty!(tested_pairs)
        bounds_valid = false
        if enable_unary
            _expired(deadline_ns) && return finish(:deadline)
            rem_w0 = Int(max_work) - (g_work_tot + t_work_tot + mat_work_tot)
            rem_ex0 = Int(max_exact_work) - ex_work_tot
            bounds_valid, b_reason, b_gw, b_exw = _mc_try_refresh_bounds!(
                W_lo, M_hi, G_hi, H_hi, ws, mt, n_cands, rem_w0, rem_ex0, deadline_ns,
            )
            g_work_tot += b_gw
            ex_work_tot += b_exw
            b_reason === :deadline && return finish(:deadline)
            for u in cand_indices
                st.fixed[u] == 2 || continue
                _expired(deadline_ns) && return finish(:deadline)
                ded_count < max_deductions || return finish(:deduction_limit)
                rem_w = Int(max_work) - (g_work_tot + t_work_tot + mat_work_tot)
                rem_ex = Int(max_exact_work) - ex_work_tot
                rem_w > 0 || return finish(:work_limit)
                rem_ex > 0 || return finish(:verification_limit)
                if bounds_valid && isfinite(W_lo[u]) && isfinite(G_hi[u]) && isfinite(H_hi[u])
                    req_u = _nextfloat_finite(_nextfloat_finite(2.0 * H_hi[u]) + G_hi[u])
                    if isfinite(req_u) && req_u < W_lo[u]
                        cand_count += 1
                        ex_work_tot += 1
                        continue
                    end
                end
                cand_count += 1
                raw_step, reason, method, _, tris_used, gw, tw, exw = _maxcut_witness(
                    ws, u, 0;
                    map=map, allow_weak=allow_weak, max_triangles=mt,
                    max_work=rem_w, max_exact_work=rem_ex, deadline_ns=deadline_ns,
                    predecessors=st.proof_count, scope_length=length(st.callers),
                    w0_cache=w0_cache,
                )
                g_work_tot += gw
                t_work_tot += tw
                ex_work_tot += exw
                reason in (:deadline, :work_limit, :verification_limit) && return finish(reason)
                raw_step === nothing && continue
                step = map === nothing ? raw_step :
                    MaxCutStep(
                        u, 0, raw_step.anchor, raw_step.orig_sign, raw_step.orig_sign, raw_step.value,
                        deepcopy(raw_step.margin), deepcopy(raw_step.direct_weight),
                        deepcopy(raw_step.non_triangle_slack), _deepcopy_tuple(raw_step.triangles, IdDict()),
                        deepcopy(_physical(st, st.constant)), raw_step.predecessors, raw_step.method,
                        raw_step.scope_length, raw_step.persistency,
                    )
                rem_w2 = Int(max_work) - (g_work_tot + t_work_tot + mat_work_tot)
                rep = _fix!(ws, u, step.value; proof=step, max_work=rem_w2, deadline_ns=deadline_ns)
                mat_work_tot += rep.edge_visits
                rep.stop_reason === :applied || return finish(rep.stop_reason)
                w0_cache[] = nothing
                bounds_valid = false
                ded_count += 1
                unary_count += 1
                method === :maxcut_edge ? (edge_count += 1) : (tri_count += 1)
                tris_total += tris_used
                mapped_val = S(map === nothing ? step.value : _map_index_value(map, u, step.value))
                push!(fixings, deepcopy(s.labels[u]) => mapped_val)
                changed_in_sweep = true
            end
        end
        if enable_pairs
            if !bounds_valid
                _expired(deadline_ns) && return finish(:deadline)
                rem_w0 = Int(max_work) - (g_work_tot + t_work_tot + mat_work_tot)
                rem_ex0 = Int(max_exact_work) - ex_work_tot
                bounds_valid, b_reason, b_gw, b_exw = _mc_try_refresh_bounds!(
                    W_lo, M_hi, G_hi, H_hi, ws, mt, n_cands, rem_w0, rem_ex0, deadline_ns,
                )
                g_work_tot += b_gw
                ex_work_tot += b_exw
                b_reason === :deadline && return finish(:deadline)
            end
            for u in cand_indices
                while st.fixed[u] == 2 && st.degrees[u] >= 1
                    _expired(deadline_ns) && return finish(:deadline)
                    ded_count < max_deductions || return finish(:deduction_limit)
                    nbrs = Int[w for (w, q) in st.adjacency[u] if st.fixed[w] == 2 && !iszero(q)]
                    sort!(nbrs)
                    restarted_u = false
                    for v in nbrs
                        (st.fixed[u] == 2 && st.fixed[v] == 2) || continue
                        pos_uv = get(st.adj_pos[u], v, 0)
                        pos_uv == 0 && continue
                        q = _physical(st, st.adjacency[u][pos_uv].second)
                        iszero(q) && continue
                        pair_key = u < v ? (u, v) : (v, u)
                        pair_key in tested_pairs && continue
                        _expired(deadline_ns) && return finish(:deadline)
                        ded_count < max_deductions || return finish(:deduction_limit)
                        rem_w = Int(max_work) - (g_work_tot + t_work_tot + mat_work_tot)
                        rem_ex = Int(max_exact_work) - ex_work_tot
                        rem_w > 0 || return finish(:work_limit)
                        rem_ex > 0 || return finish(:verification_limit)
                        if bounds_valid && isfinite(W_lo[u]) && isfinite(G_hi[u]) && isfinite(W_lo[v]) && isfinite(G_hi[v])
                            q_lo, q_hi = _enclose(q)
                            j_uv_hi = _nextfloat_finite(scale_inv * max(abs(q_lo), abs(q_hi)))
                            two_j = _nextfloat_finite(2.0 * j_uv_hi)
                            req_u = _nextfloat_finite(two_j + G_hi[u])
                            req_v = _nextfloat_finite(two_j + G_hi[v])
                            if isfinite(req_u) && isfinite(req_v) && req_u < W_lo[u] && req_v < W_lo[v]
                                push!(tested_pairs, pair_key)
                                cand_count += 1
                                g_work_tot += 1
                                ex_work_tot += 1
                                continue
                            end
                        end
                        f_uv = _contraction_fill(st, u, v)
                        f_vu = _contraction_fill(st, v, u)
                        elim, rep_v, f_chosen = f_uv <= f_vu ? (u, v, f_uv) : (v, u, f_vu)
                        if f_chosen > mf
                            fill_skipped = true
                            push!(tested_pairs, pair_key)
                            continue
                        end
                        push!(tested_pairs, pair_key)
                        cand_count += 1
                        raw_step, reason, method, _, tris_used, gw, tw, exw = _maxcut_witness(
                            ws, elim, rep_v;
                            map=map, allow_weak=allow_weak, max_triangles=mt,
                            max_work=rem_w, max_exact_work=rem_ex, deadline_ns=deadline_ns,
                            predecessors=st.proof_count, scope_length=length(st.callers),
                            w0_cache=w0_cache,
                        )
                        g_work_tot += gw
                        t_work_tot += tw
                        ex_work_tot += exw
                        reason in (:deadline, :work_limit, :verification_limit) && return finish(reason)
                        raw_step === nothing && continue
                        step = map === nothing ? raw_step :
                            MaxCutStep(
                                elim, rep_v, raw_step.anchor, raw_step.orig_sign, raw_step.orig_sign, 0,
                                deepcopy(raw_step.margin), deepcopy(raw_step.direct_weight),
                                deepcopy(raw_step.non_triangle_slack), _deepcopy_tuple(raw_step.triangles, IdDict()),
                                deepcopy(_physical(st, st.constant)), raw_step.predecessors, raw_step.method,
                                raw_step.scope_length, raw_step.persistency,
                            )
                        const_delta, field_deltas, quad_deltas = _relation_deltas(ws, elim, rep_v, step.orig_sign)
                        rem_w2 = Int(max_work) - (g_work_tot + t_work_tot + mat_work_tot)
                        rep_apply = _apply_reduction!(
                            ws, elim, Int8(3), step, const_delta, field_deltas, quad_deltas;
                            max_work=rem_w2, deadline_ns=deadline_ns, precharged_visits=0,
                        )
                        mat_work_tot += rep_apply.edge_visits
                        rep_apply.stop_reason === :applied || return finish(rep_apply.stop_reason)
                        w0_cache[] = nothing
                        empty!(tested_pairs)
                        bounds_valid = false
                        ded_count += 1
                        pair_count += 1
                        method === :maxcut_edge ? (edge_count += 1) : (tri_count += 1)
                        tris_total += tris_used
                        fill_total += f_chosen
                        push!(contractions, (deepcopy(s.labels[elim]), deepcopy(s.labels[rep_v]), raw_step.sign))
                        changed_in_sweep = true
                        restarted_u = (elim != u)
                        break
                    end
                    restarted_u || break
                end
            end
        end
        changed_in_sweep || break
    end
    stop = ded_count > 0 ? :quiescent : (fill_skipped ? :fill_limit : :no_persistency)
    return finish(stop)
end

"""
    contract_relation!(ws, eliminated, representative; sign=nothing, map=nothing,
                       allow_weak=false, enable_probing=false, enable_roof_scc=false,
                       witness=nothing, max_rounds=1, max_trial_fixes=typemax(Int),
                       max_work=typemax(Int), max_exact_work=typemax(Int), deadline_ns=nothing)

Certify and transactionally contract `eliminated` into `representative` under
``t_{\\text{eliminated}} = \\sigma t_{\\text{representative}}``, recording a
[`RelationStep`](@ref) on the reversible trail and updating surviving fields,
degrees and adjacency in ``O(\\text{touched})`` work. Returns an [`UpdateReport`](@ref).
"""
function contract_relation!(ws::Workspace, eliminated, representative;
                            sign::Union{Nothing,Int}=nothing,
                            map::Union{Nothing,DomainGaugeMap}=nothing,
                            allow_weak::Bool=false,
                            enable_probing::Bool=false,
                            enable_roof_scc::Bool=false,
                            witness=nothing,
                            max_rounds=1,
                            max_trial_fixes=typemax(Int),
                            max_work=typemax(Int), max_exact_work=typemax(Int), deadline_ns=nothing)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    _limits(max_rounds, nothing)
    _limits(max_trial_fixes, nothing)
    map === nothing || _validate_domain_map(ws, map)
    w_unmapped = witness === nothing ? nothing : _extract_witness_state(ws, witness, map)
    u = _variable(ws, eliminated)
    v = _variable(ws, representative)
    st = ws._state
    raw_step, reason, _, visits, _, exact_work = _relation_witness(
        ws, u, v; sign, map, allow_weak, max_work, max_exact_work, deadline_ns,
        predecessors=st.proof_count, scope_length=length(st.callers),
    )
    orig_req_sign = (sign === nothing || map === nothing) ? sign : (map.gauge[u] * map.gauge[v] * Int(sign))
    if raw_step === nothing && enable_probing && !(reason in (:already_fixed, :zero_scale, :deadline, :work_limit, :verification_limit))
        p_step, p_reason, _, p_visits, _, p_exact = _probing_relation_witness(
            ws, u, v;
            sign=orig_req_sign, map=nothing, max_rounds=max_rounds, max_trial_fixes=max_trial_fixes,
            max_work=Int(max_work) - visits, max_exact_work=Int(max_exact_work) - exact_work,
            deadline_ns=deadline_ns, predecessors=st.proof_count, scope_length=length(st.callers),
        )
        visits += p_visits
        exact_work += p_exact
        if p_step !== nothing
            raw_step = p_step
            reason = :proved
        elseif p_reason in (:deadline, :work_limit, :verification_limit)
            reason = p_reason
        end
    end
    if raw_step === nothing && enable_roof_scc && !(reason in (:already_fixed, :zero_scale, :deadline, :work_limit, :verification_limit))
        r_step, r_reason, _, r_visits, _, r_exact = _roof_scc_relation_witness(
            ws, u, v;
            sign=orig_req_sign, map=nothing, witness=witness, _prevalidated_witness=w_unmapped,
            max_work=Int(max_work) - visits, max_exact_work=Int(max_exact_work) - exact_work,
            deadline_ns=deadline_ns, predecessors=st.proof_count, scope_length=length(st.callers),
        )
        visits += r_visits
        exact_work += r_exact
        if r_step !== nothing
            raw_step = r_step
            reason = :proved
        elseif r_reason in (:deadline, :work_limit, :verification_limit)
            reason = r_reason
        end
    end
    raw_step === nothing && return UpdateReport(reason, visits, 0)
    step = (map === nothing || raw_step.method in (:probing_pair, :roof_scc_pair)) ? raw_step :
        RelationStep(u, v, raw_step.orig_sign, raw_step.orig_sign,
                     deepcopy(raw_step.lower), deepcopy(raw_step.upper), deepcopy(_physical(st, st.constant)),
                     raw_step.predecessors, raw_step.method, raw_step.scope_length, raw_step.persistency,
                     deepcopy(raw_step.witness))
    const_delta, field_deltas, quad_deltas = _relation_deltas(ws, u, v, step.orig_sign)
    return _apply_reduction!(
        ws, u, Int8(3), step, const_delta, field_deltas, quad_deltas;
        max_work, deadline_ns, precharged_visits=visits,
    )
end

function _commit_block_elimination!(
    ws::Workspace,
    steps::Vector{EliminationStep};
    max_fill::Int=typemax(Int),
    max_work::Int=typemax(Int),
    deadline_ns=nothing,
    precharged_visits::Int=0,
)
    st = ws._state
    actual_fill = _elimination_fill(st, steps[end].quadratic_deltas)
    if actual_fill > max_fill
        return (UpdateReport(:fill_limit, precharged_visits, 0), 0, actual_fill)
    end
    k = length(steps)
    st.serial <= typemax(UInt64) - UInt64(k + 1) ||
        throw(ArgumentError("trail serial exhausted; reset workspace"))
    _reserve!(st.trail, length(st.trail) + k + 1)
    cp = checkpoint(ws)
    apply_visits = 0
    for r in 1:k
        step_r = steps[r]
        field_deltas = Pair{Int,_Exact}[p for p in step_r.linear_deltas]
        quad_deltas = Tuple{Int,Int,_Exact}[t for t in step_r.quadratic_deltas]
        rem_w = max_work - precharged_visits - apply_visits
        rep = _apply_reduction!(
            ws, step_r.variable, Int8(4), step_r,
            step_r.constant_delta, field_deltas, quad_deltas;
            max_work=rem_w, deadline_ns=deadline_ns, precharged_visits=0,
        )
        apply_visits += rep.edge_visits
        if rep.stop_reason !== :applied
            rollback!(ws, cp)
            return (UpdateReport(rep.stop_reason, precharged_visits + apply_visits, 0), apply_visits, 0)
        end
    end
    return (UpdateReport(:applied, precharged_visits + apply_visits, k), apply_visits, actual_fill)
end

"""
    eliminate_block!(ws, block_labels; map=nothing, tie_break=:low,
                     max_block_size=12, max_separator=2, max_fill=typemax(Int),
                     require_unique=false, max_work=typemax(Int),
                     max_exact_work=typemax(Int), deadline_ns=nothing)

Certify and transactionally eliminate a connected active block `block_labels`
of size `2 <= |B| <= max_block_size` across its external active separator
``S = N(B)`` of size `0 <= |S| <= max_separator <= 2`, recording a batch of
`|B|` [`EliminationStep`](@ref)s on the reversible trail and updating surviving
separator fields, fill edges and degrees. Returns an [`UpdateReport`](@ref) with
`changed == |B|` when applied.
"""
function eliminate_block!(
    ws::Workspace,
    block_labels;
    map::Union{Nothing,DomainGaugeMap}=nothing,
    tie_break::Symbol=:low,
    max_block_size=12,
    max_separator=2,
    max_fill=typemax(Int),
    require_unique::Bool=false,
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    max_fill isa Integer && !(max_fill isa Bool) && 0 <= max_fill <= typemax(Int) ||
        throw(ArgumentError("max_fill must be a nonnegative machine-sized integer"))
    map === nothing || _validate_domain_map(ws, map)
    block_vars = Int[_variable(ws, lbl) for lbl in block_labels]
    st = ws._state
    steps, reason, _, visits, _ = _block_elimination_witness(
        ws, block_vars;
        map, tie_break, max_block_size, max_separator, require_unique,
        max_work, max_exact_work, deadline_ns,
        predecessors=st.proof_count, scope_length=length(st.callers),
    )
    steps === nothing && return UpdateReport(reason, visits, 0)
    rep, _, _ = _commit_block_elimination!(
        ws, steps;
        max_fill=Int(max_fill), max_work=Int(max_work),
        deadline_ns=deadline_ns, precharged_visits=visits,
    )
    return rep
end

"""
    eliminate_variable!(ws, label; map=nothing, tie_break=:low, max_degree=2,
                        max_work=typemax(Int), max_exact_work=typemax(Int),
                        deadline_ns=nothing)

Certify and transactionally eliminate a free variable of active degree
`0..max_degree` (default `max_degree=2`) from `ws`, recording an
[`EliminationStep`](@ref) with its exact argmin reconstruction table and
updating surviving neighbor fields, fill edges and degrees on the reversible
trail. Higher-degree variables are refused with `:degree_too_high`. When a
collection of labels is passed, delegates to [`eliminate_block!`](@ref).
Returns an [`UpdateReport`](@ref).
"""
function eliminate_variable!(ws::Workspace, label;
                             map::Union{Nothing,DomainGaugeMap}=nothing,
                             tie_break::Symbol=:low,
                             max_degree=2,
                             max_block_size=12,
                             max_separator=2,
                             max_fill=typemax(Int),
                             require_unique::Bool=false,
                             max_work=typemax(Int), max_exact_work=typemax(Int), deadline_ns=nothing)
    if label isa Union{AbstractVector,Tuple,AbstractSet} && !haskey(ws._state.labels, label)
        return eliminate_block!(
            ws, label;
            map, tie_break, max_block_size, max_separator, max_fill,
            require_unique, max_work, max_exact_work, deadline_ns,
        )
    end
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    map === nothing || _validate_domain_map(ws, map)
    u = _variable(ws, label)
    st = ws._state
    raw_step, reason, _, visits, _ = _elimination_witness(
        ws, u; map, tie_break, max_degree, max_work, max_exact_work, deadline_ns,
        predecessors=st.proof_count, scope_length=length(st.callers),
    )
    raw_step === nothing && return UpdateReport(reason, visits, 0)
    step = map === nothing ? raw_step :
        EliminationStep(u, raw_step.neighbors, raw_step.table,
                        deepcopy(raw_step.constant_delta), deepcopy(raw_step.linear_deltas),
                        deepcopy(raw_step.quadratic_deltas), deepcopy(_physical(st, st.constant)),
                        raw_step.predecessors, raw_step.scope_length, raw_step.unique_argmin)
    field_deltas = Pair{Int,_Exact}[p for p in step.linear_deltas]
    quad_deltas = Tuple{Int,Int,_Exact}[t for t in step.quadratic_deltas]
    return _apply_reduction!(
        ws, u, Int8(4), step, step.constant_delta, field_deltas, quad_deltas;
        max_work, deadline_ns, precharged_visits=visits,
    )
end

_is_exact_float64(q::_Exact) = (v = Float64(q); isfinite(v) && _Exact(v) == q)
function _is_float64_exact_elimination(step::EliminationStep)
    return step.unique_argmin && _is_exact_float64(step.constant_delta) &&
           all(p -> _is_exact_float64(p.second), step.linear_deltas) &&
           all(t -> _is_exact_float64(t[3]), step.quadratic_deltas)
end

function _is_float64_exact_block_elimination(steps::Vector{EliminationStep})
    last_step = steps[end]
    wit = last_step.block_witness::_BlockEliminationWitness
    return _is_float64_exact_elimination(last_step) && all(_is_exact_float64, wit.block_phi)
end

function _check_closed_separator_block(
    u_0::Int,
    s1::Int,
    s2::Int,
    is_cand::BitVector,
    act_nbrs::Vector{Vector{Int}},
    max_block_size::Int,
    max_separator::Int,
    rejected_blocks::Set{Tuple{Vararg{Int}}},
)
    q = Int[u_0]
    head = 1
    while head <= length(q) && head <= max_block_size
        v = q[head]
        head += 1
        for w in act_nbrs[v]
            if w >= u_0 && is_cand[w] && w != s1 && w != s2
                !(w in q) && push!(q, w)
            end
        end
    end
    if head > length(q) && 2 <= length(q) <= max_block_size
        B = sort(q)
        b_tup = Tuple(B)
        if !(b_tup in rejected_blocks)
            sep = Int[]
            for v in B
                for w in act_nbrs[v]
                    if !insorted(w, B) && !(w in sep)
                        push!(sep, w)
                        length(sep) > max_separator && break
                    end
                end
                length(sep) > max_separator && break
            end
            if length(sep) <= max_separator
                return (true, length(sep), B, q)
            end
        end
    end
    return (false, 0, Int[], q)
end

function _find_separator_blocks(
    ws::Workspace;
    max_block_size::Int=12,
    max_separator::Int=2,
    rejected_blocks::Set{Tuple{Vararg{Int}}}=Set{Tuple{Vararg{Int}}}(),
    max_work::Int=typemax(Int),
    deadline_ns=nothing,
)
    st = ws._state
    n = length(ws._snapshot.labels)
    D_max = max_block_size + max_separator - 1
    is_cand = falses(n)
    act_nbrs = [Int[] for _ in 1:n]
    visits = 0
    for u in 1:n
        _expired(deadline_ns) && return (Vector{Int}[], :deadline, visits)
        (st.fixed[u] == 2 && 1 <= st.degrees[u] <= D_max) || continue
        adj_len = length(st.adjacency[u])
        adj_len <= max_work - visits || return (Vector{Int}[], :work_limit, visits)
        for (w, q) in st.adjacency[u]
            _expired(deadline_ns) && return (Vector{Int}[], :deadline, visits)
            visits += 1
            (st.fixed[w] == 2 && !iszero(q)) && push!(act_nbrs[u], w)
        end
        if !isempty(act_nbrs[u])
            sort!(act_nbrs[u])
            is_cand[u] = true
        end
    end
    for u in 1:n
        is_cand[u] || continue
        high_deg = count(w -> !(st.fixed[w] == 2 && 1 <= st.degrees[w] <= D_max), act_nbrs[u])
        high_deg > max_separator && (is_cand[u] = false)
    end
    found = Tuple{Int,Int,Vector{Int}}[]
    seen_blocks = Set{Tuple{Vararg{Int}}}()
    for u_0 in 1:n
        is_cand[u_0] || continue
        _expired(deadline_ns) && return (Vector{Int}[], :deadline, visits)
        forced_u0 = count(w -> w < u_0 || !is_cand[w], act_nbrs[u_0])
        forced_u0 <= max_separator || continue
        ok0, sep0, B0, q0 = _check_closed_separator_block(
            u_0, 0, 0, is_cand, act_nbrs, max_block_size, max_separator, rejected_blocks,
        )
        if ok0
            bt0 = Tuple(B0)
            if !(bt0 in seen_blocks)
                push!(seen_blocks, bt0)
                push!(found, (sep0, -length(B0), B0))
            end
        end
        if max_separator >= 1 && forced_u0 <= max_separator - 1
            cand_s1 = q0[2:min(length(q0), max_block_size + 1)]
            seen_pairs = Set{Tuple{Int,Int}}()
            for s1 in reverse(cand_s1)
                _expired(deadline_ns) && return (Vector{Int}[], :deadline, visits)
                ok1, sep1, B1, q1 = _check_closed_separator_block(
                    u_0, s1, 0, is_cand, act_nbrs, max_block_size, max_separator, rejected_blocks,
                )
                if ok1
                    bt1 = Tuple(B1)
                    if !(bt1 in seen_blocks)
                        push!(seen_blocks, bt1)
                        push!(found, (sep1, -length(B1), B1))
                    end
                end
                if max_separator >= 2 && forced_u0 == 0
                    cand_s2 = q1[2:min(length(q1), max_block_size + 1)]
                    for s2 in reverse(cand_s2)
                        pair_key = s1 < s2 ? (s1, s2) : (s2, s1)
                        pair_key in seen_pairs && continue
                        push!(seen_pairs, pair_key)
                        ok2, sep2, B2, _ = _check_closed_separator_block(
                            u_0, s1, s2, is_cand, act_nbrs, max_block_size, max_separator, rejected_blocks,
                        )
                        if ok2
                            bt2 = Tuple(B2)
                            if !(bt2 in seen_blocks)
                                push!(seen_blocks, bt2)
                                push!(found, (sep2, -length(B2), B2))
                            end
                        end
                    end
                end
            end
        end
    end
    sort!(found)
    return (Vector{Int}[t[3] for t in found], :ok, visits)
end

function _step_block_elimination!(
    ws::Workspace,
    max_block_size::Int,
    max_separator::Int,
    mf::Int,
    map::Union{Nothing,DomainGaugeMap},
    tie_break::Symbol,
    direction::Int,
    rem_work::Int,
    rem_exact::Int,
    rem_deductions::Int,
    deadline_ns;
    require_unique::Bool=false,
    allow_exact_fallback::Bool=true,
    rejected_blocks::Set{Tuple{Vararg{Int}}}=Set{Tuple{Vararg{Int}}}(),
)
    _expired(deadline_ns) && return (:deadline, 0, 0, 0, 0, 0, 0, false)
    rem_work > 0 || return (:work_limit, 0, 0, 0, 0, 0, 0, false)
    direction == 0 && return (:none, 0, 0, 0, 0, 0, 0, false)
    blocks, f_reason, scan_visits = _find_separator_blocks(
        ws;
        max_block_size=max_block_size,
        max_separator=max_separator,
        rejected_blocks=rejected_blocks,
        max_work=rem_work,
        deadline_ns=deadline_ns,
    )
    f_reason !== :ok && return (f_reason, 0, scan_visits, 0, 0, 0, 0, false)
    isempty(blocks) && return (:none, 0, scan_visits, 0, 0, 0, 0, false)
    st = ws._state
    cand_count = 0
    edges_used = scan_visits
    exact_used = 0
    fb_used = 0
    fill_blocked = false
    ded_blocked = false
    for B in blocks
        _expired(deadline_ns) && return (:deadline, cand_count, edges_used, 0, exact_used, fb_used, 0, fill_blocked)
        k = length(B)
        rem_w = rem_work - cand_count - edges_used
        rem_ex = rem_exact - exact_used
        rem_w > 0 || return (:work_limit, cand_count, edges_used, 0, exact_used, fb_used, 0, fill_blocked)
        rem_ex > 0 || return (:verification_limit, cand_count, edges_used, 0, exact_used, fb_used, 0, fill_blocked)
        cand_count += 1
        steps, w_reason, _, w_visits, w_exact = _block_elimination_witness(
            ws, B;
            map=map, tie_break=tie_break, max_block_size=max_block_size,
            max_separator=max_separator, require_unique=require_unique,
            max_work=rem_w, max_exact_work=rem_ex, deadline_ns=deadline_ns,
            predecessors=st.proof_count, scope_length=length(st.callers),
        )
        edges_used += w_visits
        exact_used += w_exact
        w_reason in (:deadline, :work_limit, :verification_limit) &&
            return (w_reason, cand_count, edges_used, 0, exact_used, fb_used, 0, fill_blocked)
        if steps === nothing
            push!(rejected_blocks, Tuple(B))
            continue
        end
        dfb = _is_float64_exact_block_elimination(steps) ? 0 : 1
        fb_used += dfb
        (!allow_exact_fallback && dfb > 0) &&
            return (:unsupported_arithmetic, cand_count, edges_used, 0, exact_used, fb_used, 0, fill_blocked)
        actual_fill = _elimination_fill(st, steps[end].quadratic_deltas)
        if actual_fill > mf
            push!(rejected_blocks, Tuple(B))
            fill_blocked = true
            continue
        end
        if k > rem_deductions
            ded_blocked = true
            continue
        end
        rep, apply_visits, _ = _commit_block_elimination!(
            ws, steps;
            max_fill=mf, max_work=rem_work - cand_count - edges_used,
            deadline_ns=deadline_ns, precharged_visits=0,
        )
        edges_used += apply_visits
        exact_used += k + 3 * length(steps[end].neighbors)
        rep.stop_reason === :applied ||
            return (rep.stop_reason, cand_count, edges_used, 0, exact_used, fb_used, 0, fill_blocked)
        return (:applied, cand_count, edges_used, k, exact_used, fb_used, actual_fill, fill_blocked)
    end
    return (ded_blocked ? :deduction_limit : :none, cand_count, edges_used, 0, exact_used, fb_used, 0, fill_blocked)
end

function _step_elimination_queue!(
    ws::Workspace,
    md::Int,
    mf::Int,
    map::Union{Nothing,DomainGaugeMap},
    tie_break::Symbol,
    direction::Int,
    rem_work::Int,
    rem_exact::Int,
    deadline_ns;
    min_bucket::Int=1,
    allow_exact_fallback::Bool=true,
)
    st = ws._state
    _expired(deadline_ns) && return (:deadline, 0, 0, 0, 0, 0, 0)
    rem_work > 0 || return (:work_limit, 0, 0, 0, 0, 0, 0)
    if _next_elim_bucket(st, md; min_bucket) == 0
        _requeue_deferred_elim!(ws, md, mf; min_bucket)
    end
    b = _next_elim_bucket(st, md; min_bucket)
    u = st.elim_queues[b][st.elim_heads[b]]
    if st.fixed[u] != 2 || direction == 0 || st.degrees[u] != b - 1 || (b == 4 && !_is_quadratic_deg3(ws, u))
        _pop_elim_queue!(ws, b)
        return (:continue, 1, 0, 0, 0, 0, 0)
    end
    d_u = st.degrees[u]
    adj_len = length(st.adjacency[u])
    num_states = 1 << d_u
    max_quad_deltas = (d_u * (d_u - 1)) >> 1
    total_edge_need = 2 * adj_len + 2 * max_quad_deltas
    total_exact_need = num_states + 1 + 3 * d_u
    total_edge_need <= rem_work - 1 || return (:work_limit, 0, 0, 0, 0, 0, 0)
    total_exact_need <= rem_exact || return (:verification_limit, 0, 0, 0, 0, 0, 0)
    raw_step, w_reason, _, w_visits, w_exact = _elimination_witness(
        ws, u; map, tie_break, max_degree=md,
        max_work=rem_work - 1,
        max_exact_work=rem_exact,
        deadline_ns,
        predecessors=st.proof_count,
        scope_length=length(st.callers),
    )
    raw_step === nothing && return (w_reason, 1, w_visits, 0, w_exact, 0, 0)
    dfb = _is_float64_exact_elimination(raw_step) ? 0 : 1
    (!allow_exact_fallback && dfb > 0) && return (:unsupported_arithmetic, 1, w_visits, 0, w_exact, 1, 0)
    actual_fill = _elimination_fill(st, raw_step.quadratic_deltas)
    if actual_fill > mf
        _pop_elim_queue!(ws, b, actual_fill)
        return (:continue, 1, w_visits, 0, w_exact, dfb, 0)
    end
    step = map === nothing ? raw_step :
        EliminationStep(u, raw_step.neighbors, raw_step.table,
                        deepcopy(raw_step.constant_delta), deepcopy(raw_step.linear_deltas),
                        deepcopy(raw_step.quadratic_deltas), deepcopy(_physical(st, st.constant)),
                        raw_step.predecessors, raw_step.scope_length, raw_step.unique_argmin)
    field_deltas = Pair{Int,_Exact}[p for p in step.linear_deltas]
    quad_deltas = Tuple{Int,Int,_Exact}[t for t in step.quadratic_deltas]
    st.serial <= typemax(UInt64) - 2 || throw(ArgumentError("trail serial exhausted; reset workspace"))
    _reserve!(st.trail, length(st.trail) + 2)
    rep = _apply_reduction!(
        ws, u, Int8(4), step, step.constant_delta, field_deltas, quad_deltas;
        max_work=rem_work - 1 - w_visits, deadline_ns, precharged_visits=0,
    )
    de = w_visits + rep.edge_visits
    dx = w_exact + 1 + 3 * length(step.neighbors)
    rep.stop_reason === :applied || return (rep.stop_reason, 1, de, 0, dx, dfb, 0)
    _pop_elim_queue!(ws, b)
    return (:applied, 1, de, 1, dx, dfb, actual_fill)
end

"""
    eliminate_low_degree!(ws; map=nothing, max_degree=2, max_fill=typemax(Int),
                          tie_break=:low, cascade_dominance=false,
                          allow_weak_dominance=false, enable_blocks=false,
                          max_block_size=12, max_separator=2,
                          require_unique_blocks=false, max_work=typemax(Int),
                          max_deductions=typemax(Int), max_exact_work=typemax(Int),
                          deadline_ns=nothing)

Run queue-driven exact local elimination for free vertices of active degree
`0 <= degree(ws, label) <= max_degree` (default `max_degree=2`; `max_degree=3`
enables guarded degree-three Ising reduction whenever the local conditional minimum has
zero cubic Fourier coefficient `α_123 = 0`) without
scanning the whole graph per elimination. Eliminations that would introduce more
than `max_fill` new fill edges are skipped and deferred. When
`enable_blocks=true`, also discovers and eliminates connected active vertex
blocks `2 <= |B| <= max_block_size` separated from the rest of the active graph
by a boundary `0 <= |N(B)| <= max_separator <= 2` (0-separator small components,
1-separator articulation-point pendant blocks, and 2-separator biconnected blocks).
When `cascade_dominance=true` (requiring `Workspace(model; rules=:dominance)`,
`rules=:elimination`, `rules=:relations` or `rules=:mixed`), dirty dominance candidates are
interleaved with low-degree eliminations so dominance fixings that drop neighbor
degrees to `<= max_degree` and local eliminations that strengthen neighbor
derivative bounds cascade automatically. Returns a [`PropagationReport`](@ref).
"""
function eliminate_low_degree!(
    ws::Workspace;
    map::Union{Nothing,DomainGaugeMap}=nothing,
    max_degree=2,
    max_fill=typemax(Int),
    tie_break::Symbol=:low,
    cascade_dominance::Bool=false,
    allow_weak_dominance::Bool=false,
    enable_blocks::Bool=false,
    max_block_size=12,
    max_separator=2,
    require_unique_blocks::Bool=false,
    max_work=typemax(Int),
    max_deductions=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_deductions, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    max_degree isa Integer && !(max_degree isa Bool) && 0 <= max_degree <= 3 ||
        throw(ArgumentError("eliminate_low_degree! supports max_degree in 0..3"))
    max_fill isa Integer && !(max_fill isa Bool) && 0 <= max_fill <= typemax(Int) ||
        throw(ArgumentError("max_fill must be a nonnegative machine-sized integer"))
    max_block_size isa Integer && !(max_block_size isa Bool) && 2 <= max_block_size <= _MAX_BLOCK_ELIMINATION_SIZE ||
        throw(ArgumentError("max_block_size must be an integer between 2 and $_MAX_BLOCK_ELIMINATION_SIZE"))
    max_separator isa Integer && !(max_separator isa Bool) && 0 <= max_separator <= 2 ||
        throw(ArgumentError("max_separator must be an integer between 0 and 2"))
    tie_break in (:low, :high) || throw(ArgumentError("tie_break must be :low or :high"))
    map === nothing || _validate_domain_map(ws, map)
    st = ws._state
    if cascade_dominance
        st.rules in (:dominance, :elimination, :relations, :mixed) ||
            throw(ArgumentError("cascade_dominance requires Workspace(model; rules=:dominance), rules=:elimination, rules=:relations or rules=:mixed"))
    end
    md = Int(max_degree)
    mf = Int(max_fill)
    mbs = Int(max_block_size)
    msep = Int(max_separator)
    candidates, edges, deductions, exact = 0, 0, 0, 0
    function pending_count()
        p = cascade_dominance ? (length(st.queue) - st.head + 1) : 0
        @inbounds for b in 1:(md + 1)
            p += length(st.elim_queues[b]) - st.elim_heads[b] + 1
        end
        p += _count_deferred_elim(ws, md, mf)
        return p
    end
    finish(reason) = _propagation_report!(ws, reason, candidates, edges, deductions, exact;
                                          pending=pending_count())
    direction = _direction(ws._snapshot)
    blocks_quiescent = !enable_blocks
    rejected_blocks = Set{Tuple{Vararg{Int}}}()
    while _next_elim_bucket(st, md) != 0 || _next_deferred_elim(ws, md, mf) != 0 ||
          (cascade_dominance && st.head <= length(st.queue)) || !blocks_quiescent
        if cascade_dominance && st.head <= length(st.queue)
            _expired(deadline_ns) && return finish(:deadline)
            deductions < max_deductions || return finish(:deduction_limit)
            status, dc, de, dd, dx = _step_dominance_queue!(
                ws, direction, allow_weak_dominance,
                Int(max_work - candidates - edges), Int(max_exact_work - exact), deadline_ns,
            )
            candidates += dc
            edges += de
            deductions += dd
            exact += dx
            if dd > 0 && enable_blocks
                blocks_quiescent = false
                empty!(rejected_blocks)
            end
            status in (:applied, :continue) || return finish(status)
            continue
        end
        if _next_elim_bucket(st, md) != 0 || _next_deferred_elim(ws, md, mf) != 0
            _expired(deadline_ns) && return finish(:deadline)
            deductions < max_deductions || return finish(:deduction_limit)
            status, dc, de, dd, dx, _, _ = _step_elimination_queue!(
                ws, md, mf, map, tie_break, direction,
                Int(max_work - candidates - edges), Int(max_exact_work - exact), deadline_ns,
            )
            candidates += dc
            edges += de
            deductions += dd
            exact += dx
            if dd > 0 && enable_blocks
                blocks_quiescent = false
                empty!(rejected_blocks)
            end
            status in (:applied, :continue) || return finish(status)
            continue
        end
        _expired(deadline_ns) && return finish(:deadline)
        deductions < max_deductions || return finish(:deduction_limit)
        status, dc, de, dd, dx, _, _, _ = _step_block_elimination!(
            ws, mbs, msep, mf, map, tie_break, direction,
            Int(max_work - candidates - edges), Int(max_exact_work - exact),
            Int(max_deductions - deductions), deadline_ns;
            require_unique=require_unique_blocks, rejected_blocks=rejected_blocks,
        )
        candidates += dc
        edges += de
        deductions += dd
        exact += dx
        if status === :applied
            blocks_quiescent = false
            empty!(rejected_blocks)
        elseif status === :none
            blocks_quiescent = true
        else
            return finish(status)
        end
    end
    return finish(:quiescent)
end

function _try_contract_pair!(
    ws::Workspace,
    elim::Int,
    rep::Int,
    map::Union{Nothing,DomainGaugeMap},
    allow_weak::Bool,
    rem_work::Int,
    rem_exact::Int,
    deadline_ns;
    reserve_pop::Bool=false,
    allow_exact_fallback::Bool=true,
)
    st = ws._state
    raw_step, w_reason, _, w_visits, w_fb, w_exact = _relation_witness(
        ws, elim, rep;
        map, allow_weak,
        max_work=rem_work,
        max_exact_work=rem_exact,
        deadline_ns,
        predecessors=st.proof_count,
        scope_length=length(st.callers),
    )
    (!allow_exact_fallback && w_fb > 0 && raw_step !== nothing) &&
        return (:unsupported_arithmetic, w_visits, w_exact, w_fb)
    raw_step === nothing && return (w_reason, w_visits, w_exact, w_fb)
    d_elim = st.degrees[elim]
    adj_elim_len = length(st.adjacency[elim])
    pos_er = get(st.adj_pos[elim], rep, 0)
    adj_er = pos_er != 0 && !iszero(st.adjacency[elim][pos_er].second)
    n_other = adj_er ? max(0, d_elim - 1) : d_elim
    apply_edge_need = adj_elim_len + 2 * n_other
    apply_exact_need = 1 + 3 * d_elim
    apply_edge_need <= rem_work - w_visits || return (:work_limit, w_visits, w_exact, w_fb)
    apply_exact_need <= rem_exact - w_exact || return (:verification_limit, w_visits, w_exact, w_fb)
    step = map === nothing ? raw_step :
        RelationStep(elim, rep, raw_step.orig_sign, raw_step.orig_sign,
                     deepcopy(raw_step.lower), deepcopy(raw_step.upper), deepcopy(_physical(st, st.constant)),
                     raw_step.predecessors, raw_step.method, raw_step.scope_length, raw_step.persistency)
    const_delta, field_deltas, quad_deltas = _relation_deltas(ws, elim, rep, step.orig_sign)
    trail_extra = reserve_pop ? 2 : 1
    st.serial <= typemax(UInt64) - UInt64(trail_extra) ||
        throw(ArgumentError("trail serial exhausted; reset workspace"))
    _reserve!(st.trail, length(st.trail) + trail_extra)
    rep_apply = _apply_reduction!(
        ws, elim, Int8(3), step, const_delta, field_deltas, quad_deltas;
        max_work=rem_work - w_visits, deadline_ns, precharged_visits=0,
    )
    return (rep_apply.stop_reason, w_visits + rep_apply.edge_visits, w_exact + apply_exact_need, w_fb)
end

@inline function _can_possibly_contract(
    ws::Workspace,
    elim::Int,
    rep::Int,
    q::Union{Integer,_Exact},
    direction::Int,
    map::Union{Nothing,DomainGaugeMap};
    check_coflip::Bool=true,
)
    st = ws._state
    return _can_possibly_contract_integer(
        ws, st, st.numeric, elim, rep, q, direction, map; check_coflip,
    )
end

# This reader neither mutates state nor invokes callbacks. Its numeric view is
# valid only for this call; the wrapper captures the current payload each time.
@inline function _can_possibly_contract_integer(
    ws::Workspace,
    st::_Incremental,
    numeric::_IntegerState{I},
    elim::Int,
    rep::Int,
    q::Union{Integer,_Exact},
    direction::Int,
    map::Union{Nothing,DomainGaugeMap};
    check_coflip::Bool=true,
) where {I<:Integer}
    s = ws._snapshot
    q isa Integer || (q = _grid_numerator(q, numeric.shift))
    (numeric.lower !== nothing && numeric.upper !== nothing) || return true
    iszero(q) && return false
    is_spin_dom = s.domain === QT.SpinDomain
    tot_scale = is_spin_dom ? 0.5 : 0.25
    j_scale = is_spin_dom ? 1.0 : 0.25
    up_e_lo, up_e_hi = _enclose_grid(st, numeric.upper[elim])
    lo_e_lo, lo_e_hi = _enclose_grid(st, numeric.lower[elim])
    tot_e_lo = _prevfloat_finite(tot_scale * _prevfloat_finite(up_e_lo - lo_e_hi))
    tot_e_hi = _nextfloat_finite(tot_scale * _nextfloat_finite(up_e_hi - lo_e_lo))
    g_e = map === nothing ? 1 : map.gauge[elim]
    g_r = map === nothing ? 1 : map.gauge[rep]
    he_raw = is_spin_dom ? numeric.fields[elim] : numeric.dual_fields[elim]
    he_lo, he_hi = _enclose_grid(st, he_raw)
    he_abs_hi = max(abs(he_lo), abs(he_hi))
    he_abs_lo = (he_lo <= 0.0 && he_hi >= 0.0) ? 0.0 : min(abs(he_lo), abs(he_hi))
    q_lo, q_hi = _enclose_grid(st, q)
    two_c_hi = _nextfloat_finite(2.0 * _nextfloat_finite(j_scale * max(abs(q_lo), abs(q_hi))))
    if isfinite(tot_e_lo) && isfinite(he_abs_hi) && isfinite(two_c_hi)
        if _nextfloat_finite(two_c_hi - he_abs_lo) < tot_e_lo
            glk_ok = (!iszero(he_raw)) && !(_nextfloat_finite(two_c_hi + he_abs_hi) < tot_e_lo)
            (!glk_ok && !check_coflip) && return false
            up_r_lo, up_r_hi = _enclose_grid(st, numeric.upper[rep])
            lo_r_lo, lo_r_hi = _enclose_grid(st, numeric.lower[rep])
            tot_r_lo = _prevfloat_finite(tot_scale * _prevfloat_finite(up_r_lo - lo_r_hi))
            tot_r_hi = _nextfloat_finite(tot_scale * _nextfloat_finite(up_r_hi - lo_r_lo))
            hr_raw = is_spin_dom ? numeric.fields[rep] : numeric.dual_fields[rep]
            hrr_lo, hrr_hi = _enclose_grid(st, hr_raw)
            hr_lo, hr_hi = (direction * g_r >= 0) ? (hrr_lo, hrr_hi) : (-hrr_hi, -hrr_lo)
            q_mapped_nonpos = (direction * (g_e * g_r) >= 0) ? (q < 0) : (q > 0)
            σ = q_mapped_nonpos ? 1 : -1
            if glk_ok
                he_pos = (direction * g_e >= 0) ? (he_raw > 0) : (he_raw < 0)
                σ_he_pos = (σ == 1) ? he_pos : !he_pos
                req_hr_hi = σ_he_pos ? hr_hi : -hr_lo
                if isfinite(tot_r_lo) && isfinite(req_hr_hi) && _nextfloat_finite(two_c_hi + req_hr_hi) < tot_r_lo
                    glk_ok = false
                end
            end
            if !glk_ok
                check_coflip || return false
                he_s_lo, he_s_hi = (direction * g_e >= 0) ? (he_lo, he_hi) : (-he_hi, -he_lo)
                hd_lo = σ == 1 ? _prevfloat_finite(he_s_lo - hr_hi) : _prevfloat_finite(he_s_lo + hr_lo)
                hd_hi = σ == 1 ? _nextfloat_finite(he_s_hi - hr_lo) : _nextfloat_finite(he_s_hi + hr_hi)
                hd_abs_lo = (hd_lo <= 0.0 && hd_hi >= 0.0) ? 0.0 : min(abs(hd_lo), abs(hd_hi))
                tot_diff_lo = max(0.0, _prevfloat_finite(tot_e_lo - tot_r_hi), _prevfloat_finite(tot_r_lo - tot_e_hi))
                if isfinite(hd_abs_lo) && isfinite(tot_diff_lo) && two_c_hi < _prevfloat_finite(hd_abs_lo + tot_diff_lo)
                    return false
                end
                orig_σ = g_e * g_r * σ
                if st.degrees[elim] < 2 || st.degrees[rep] < 2
                    two_rad_no_cancel_lo = _prevfloat_finite(hd_abs_lo + _prevfloat_finite(tot_e_lo + tot_r_lo))
                    if isfinite(two_rad_no_cancel_lo) && _nextfloat_finite(2.0 * two_c_hi) < two_rad_no_cancel_lo
                        return false
                    end
                else
                    a_small, b_large, tot_a_hi, tot_b_lo = if 2 * length(numeric.adjacency[elim]) < length(numeric.adjacency[rep])
                        (elim, rep, tot_e_hi, tot_r_lo)
                    elseif 2 * length(numeric.adjacency[rep]) < length(numeric.adjacency[elim])
                        (rep, elim, tot_r_hi, tot_e_lo)
                    elseif _has_adj_pos(st.adj_pos, rep) && !_has_adj_pos(st.adj_pos, elim)
                        (elim, rep, tot_e_hi, tot_r_lo)
                    else
                        (rep, elim, tot_r_hi, tot_e_lo)
                    end
                    base_diff_lo = _prevfloat_finite(tot_b_lo - tot_a_hi)
                    rem_budget_hi = _nextfloat_finite(_nextfloat_finite(two_c_hi - hd_abs_lo) - base_diff_lo)
                    if isfinite(rem_budget_hi)
                        rem_budget_hi < 0.0 && return false
                        delta_lo_sum = 0.0
                        for (w, q_aw) in numeric.adjacency[a_small]
                            (w != elim && w != rep && st.fixed[w] == 2 && !iszero(q_aw)) || continue
                            qaw_lo, qaw_hi = _enclose_grid(st, q_aw)
                            jaw_lo = _prevfloat_finite(j_scale * min(abs(qaw_lo), abs(qaw_hi)))
                            pos_bw = get(st.adj_pos[b_large], w, 0)
                            if pos_bw == 0
                                delta_lo_sum = _prevfloat_finite(delta_lo_sum + _prevfloat_finite(2.0 * jaw_lo))
                            else
                                q_bw = numeric.adjacency[b_large][pos_bw].second
                                if iszero(q_bw) || ((q_aw > 0) != (orig_σ > 0 ? (q_bw > 0) : (q_bw < 0)))
                                    delta_lo_sum = _prevfloat_finite(delta_lo_sum + _prevfloat_finite(2.0 * jaw_lo))
                                else
                                    qbw_lo, qbw_hi = _enclose_grid(st, q_bw)
                                    jbw_hi = _nextfloat_finite(j_scale * max(abs(qbw_lo), abs(qbw_hi)))
                                    if jaw_lo > jbw_hi
                                        delta_lo_sum = _prevfloat_finite(delta_lo_sum + _prevfloat_finite(2.0 * _prevfloat_finite(jaw_lo - jbw_hi)))
                                    end
                                end
                            end
                            delta_lo_sum > rem_budget_hi && return false
                        end
                    end
                end
            end
        end
    end
    return true
end

function _step_relation_queue!(
    ws::Workspace,
    mf::Int,
    map::Union{Nothing,DomainGaugeMap},
    allow_weak::Bool,
    direction::Int,
    rem_work::Int,
    rem_exact::Int,
    deadline_ns;
    allow_exact_fallback::Bool=true,
)
    st = ws._state
    _expired(deadline_ns) && return (:deadline, 0, 0, 0, 0, 0, 0)
    rem_work > 0 || return (:work_limit, 0, 0, 0, 0, 0, 0)
    return _step_relation_queue_integer!(
        ws, st, st.numeric, mf, map, allow_weak, direction, rem_work, rem_exact, deadline_ns;
        allow_exact_fallback,
    )
end

# Only :not_strict continues after a witness attempt; that path never applies a
# reduction. An applied attempt can replace the numeric payload and exits at
# once. Queue helpers therefore retain the stable owner rather than this view.
function _step_relation_queue_integer!(
    ws::Workspace,
    st::_Incremental,
    numeric::_IntegerState{I},
    mf::Int,
    map::Union{Nothing,DomainGaugeMap},
    allow_weak::Bool,
    direction::Int,
    rem_work::Int,
    rem_exact::Int,
    deadline_ns;
    allow_exact_fallback::Bool=true,
) where {I<:Integer}
    if st.rel_head > length(st.rel_queue)
        _requeue_deferred_rel!(ws, mf, allow_weak)
    end
    u = st.rel_queue[st.rel_head]
    if st.fixed[u] != 2 || direction == 0 || st.degrees[u] == 0
        _pop_rel_queue!(ws)
        return (:continue, 1, 0, 0, 0, 0, 0)
    end
    adj_u_len = length(numeric.adjacency[u])
    adj_u_len <= rem_work - 1 || return (:work_limit, 0, 0, 0, 0, 0, 0)
    nbrs = Pair{Int,I}[]
    sizehint!(nbrs, st.degrees[u])
    for (w, q) in numeric.adjacency[u]
        _expired(deadline_ns) && return (:deadline, 0, 0, 0, 0, 0, 0)
        if st.fixed[w] == 2 && !iszero(q)
            push!(nbrs, w => q)
        end
    end
    !issorted(nbrs; by=first) && sort!(nbrs; by=first)
    u_visits = 0
    u_exact = 0
    u_fb = 0
    called_witness = false
    min_blocked = typemax(Int)
    fills_uv = fill(-1, length(nbrs))
    cans_uv = falses(length(nbrs))
    for (idx, (v, q)) in enumerate(nbrs)
        can_uv = _can_possibly_contract_integer(ws, st, numeric, u, v, q, direction, map)
        cans_uv[idx] = can_uv
        if !can_uv && (mf == typemax(Int) || min_blocked <= mf + 1)
            continue
        end
        f_uv = _contraction_fill(st, u, v)
        fills_uv[idx] = f_uv
        if f_uv <= mf
            can_uv || continue
            called_witness = true
            status, dv, dx, dfb = _try_contract_pair!(
                ws, u, v, map, allow_weak,
                rem_work - 1 - u_visits,
                rem_exact - u_exact,
                deadline_ns;
                reserve_pop=true,
                allow_exact_fallback,
            )
            u_visits += dv
            u_exact += dx
            u_fb += dfb
            if status === :applied
                _pop_rel_queue!(ws)
                return (:applied, 1, u_visits, 1, u_exact, u_fb, f_uv)
            elseif status !== :not_strict
                return (status, 1, u_visits, 0, u_exact, u_fb, 0)
            end
        else
            min_blocked = min(min_blocked, f_uv)
        end
    end
    for (idx, (v, q)) in enumerate(nbrs)
        f_uv = fills_uv[idx]
        if f_uv <= mf && st.rel_queued[v] && st.degrees[v] - 1 <= mf
            continue
        end
        can_vu = _can_possibly_contract_integer(ws, st, numeric, v, u, q, direction, map; check_coflip=cans_uv[idx])
        if !can_vu && (mf == typemax(Int) || min_blocked <= mf + 1)
            continue
        end
        if f_uv >= 0 && f_uv <= mf && st.rel_queued[v]
            if st.degrees[v] - 1 > mf && (can_vu || min_blocked > mf + 1)
                f_vu = _contraction_fill(st, v, u)
                f_vu > mf && (min_blocked = min(min_blocked, f_vu))
            end
            continue
        end
        if f_uv < 0 && st.rel_queued[v]
            if st.degrees[v] - 1 > mf && (can_vu || min_blocked > mf + 1)
                f_vu = _contraction_fill(st, v, u)
                f_vu > mf && (min_blocked = min(min_blocked, f_vu))
            end
            continue
        end
        f_vu = _contraction_fill(st, v, u)
        if f_vu <= mf
            can_vu || continue
            called_witness = true
            status, dv, dx, dfb = _try_contract_pair!(
                ws, v, u, map, allow_weak,
                rem_work - 1 - u_visits,
                rem_exact - u_exact,
                deadline_ns;
                reserve_pop=false,
                allow_exact_fallback,
            )
            u_visits += dv
            u_exact += dx
            u_fb += dfb
            if status === :applied
                return (:applied, 1, u_visits, 1, u_exact, u_fb, f_vu)
            elseif status !== :not_strict
                return (status, 1, u_visits, 0, u_exact, u_fb, 0)
            end
        else
            min_blocked = min(min_blocked, f_vu)
        end
    end
    if allow_weak && !isempty(nbrs)
        d_u = length(nbrs)
        piv_idx = 1
        piv_deg = st.degrees[nbrs[1].first]
        @inbounds for idx in 2:d_u
            dw = st.degrees[nbrs[idx].first]
            if dw < piv_deg
                piv_deg = dw
                piv_idx = idx
            end
        end
        w_piv, q_uw_piv = nbrs[piv_idx]
        neg_q_uw_piv = -q_uw_piv
        h_u_spin = ws._snapshot.domain === QT.SpinDomain ? numeric.fields[u] : numeric.dual_fields[u]
        neg_h_u_spin = -h_u_spin
        has_sum = numeric.lower !== nothing && numeric.upper !== nothing
        tot_u_exact = has_sum ? (numeric.upper[u] - numeric.lower[u]) : zero(I)
        twin_cands = Int[]
        for (v, q_vw_piv) in numeric.adjacency[w_piv]
            _expired(deadline_ns) && return (:deadline, 1, u_visits, 0, u_exact, u_fb, 0)
            (v != u && st.fixed[v] == 2 && st.degrees[v] == d_u) || continue
            σ_cand = q_vw_piv == q_uw_piv ? 1 : (q_vw_piv == neg_q_uw_piv ? -1 : 0)
            σ_cand != 0 || continue
            h_v_spin = ws._snapshot.domain === QT.SpinDomain ? numeric.fields[v] : numeric.dual_fields[v]
            (σ_cand == 1 ? (h_v_spin == h_u_spin) : (h_v_spin == neg_h_u_spin)) || continue
            pos_uv = get(st.adj_pos[u], v, 0)
            (pos_uv == 0 || iszero(numeric.adjacency[u][pos_uv].second)) || continue
            has_sum && (numeric.upper[v] - numeric.lower[v]) != tot_u_exact && continue
            all_match = true
            @inbounds for (w, q_uw) in nbrs
                pos_vw = get(st.adj_pos[v], w, 0)
                if pos_vw == 0
                    all_match = false
                    break
                end
                q_vw = numeric.adjacency[v][pos_vw].second
                if !(σ_cand == 1 ? (q_vw == q_uw) : (q_vw == -q_uw))
                    all_match = false
                    break
                end
            end
            all_match && push!(twin_cands, v)
        end
        sort!(twin_cands)
        for v in twin_cands
            called_witness = true
            status, dv, dx, dfb = _try_contract_pair!(
                ws, u, v, map, allow_weak,
                rem_work - 1 - u_visits,
                rem_exact - u_exact,
                deadline_ns;
                reserve_pop=true,
                allow_exact_fallback,
            )
            u_visits += dv
            u_exact += dx
            u_fb += dfb
            if status === :applied
                _pop_rel_queue!(ws)
                return (:applied, 1, u_visits, 1, u_exact, u_fb, 0)
            elseif status !== :not_strict
                return (status, 1, u_visits, 0, u_exact, u_fb, 0)
            end
        end
    end
    _pop_rel_queue!(ws, min_blocked, allow_weak)
    return (:continue, 1, called_witness ? u_visits : adj_u_len, 0, u_exact, u_fb, 0)
end

"""
    contract_relations!(ws; map=nothing, allow_weak=false,
                        cascade_dominance=false, allow_weak_dominance=false,
                        enable_probing=false, enable_roof_scc=false,
                        witness=nothing, max_rounds=1, max_trial_fixes=typemax(Int),
                        max_fill=typemax(Int), max_work=typemax(Int),
                        max_deductions=typemax(Int), max_exact_work=typemax(Int),
                        deadline_ns=nothing)

Run queue-driven certified pair relation detection and signed contraction on `ws`
without scanning all vertex pairs globally. Candidate active vertices are popped
from an incremental relation queue and their active incident edges (plus exact
non-adjacent twins when `allow_weak=true`) are tested for certified pair
equivalences or implications (`:interval`, `:exact`, `:glk_pair` or `:coflip_pair`),
with optional two-branch probing pair equivalences (`enable_probing=true`,
`:probing_pair`) and roof-duality residual-SCC 2-SAT pair equivalences
(`enable_roof_scc=true`, `:roof_scc_pair`).
Contractions that would introduce more than `max_fill` new fill edges on the
representative are skipped. When `cascade_dominance=true` (requiring
`Workspace(model; rules=:dominance)`, `rules=:elimination`, `rules=:relations` or
`rules=:mixed`), dirty unary dominance candidates are interleaved with relation
contractions. Returns a [`PropagationReport`](@ref).
"""
function contract_relations!(
    ws::Workspace;
    map::Union{Nothing,DomainGaugeMap}=nothing,
    allow_weak::Bool=false,
    cascade_dominance::Bool=false,
    allow_weak_dominance::Bool=false,
    enable_probing::Bool=false,
    enable_roof_scc::Bool=false,
    witness=nothing,
    max_rounds=1,
    max_trial_fixes=typemax(Int),
    max_fill=typemax(Int),
    max_work=typemax(Int),
    max_deductions=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_deductions, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    _limits(max_rounds, nothing)
    _limits(max_trial_fixes, nothing)
    max_fill isa Integer && !(max_fill isa Bool) && 0 <= max_fill <= typemax(Int) ||
        throw(ArgumentError("max_fill must be a nonnegative machine-sized integer"))
    map === nothing || _validate_domain_map(ws, map)
    w_init = witness === nothing ? nothing : _extract_witness_state(ws, witness, map)
    st = ws._state
    s = ws._snapshot
    if cascade_dominance
        st.rules in (:dominance, :elimination, :relations, :mixed) ||
            throw(ArgumentError("cascade_dominance requires Workspace(model; rules=:dominance), rules=:elimination, rules=:relations or rules=:mixed"))
    end
    mf = Int(max_fill)
    mr = Int(max_rounds)
    mtf = Int(max_trial_fixes)
    candidates, edges, deductions, exact = 0, 0, 0, 0
    function pending_count()
        p = cascade_dominance ? (length(st.queue) - st.head + 1) : 0
        p += (length(st.rel_queue) - st.rel_head + 1) + _count_deferred_rel(st, mf, allow_weak)
        return p
    end
    finish(reason) = _propagation_report!(ws, reason, candidates, edges, deductions, exact;
                                          pending=pending_count())
    direction = _direction(s)
    low_orig = s.domain === QT.BoolDomain ? 0 : -1
    while true
        while st.rel_head <= length(st.rel_queue) || _next_deferred_rel(st, mf, allow_weak) != 0 ||
              (cascade_dominance && st.head <= length(st.queue))
            if cascade_dominance && st.head <= length(st.queue)
                _expired(deadline_ns) && return finish(:deadline)
                deductions < max_deductions || return finish(:deduction_limit)
                status, dc, de, dd, dx = _step_dominance_queue!(
                    ws, direction, allow_weak_dominance,
                    Int(max_work - candidates - edges), Int(max_exact_work - exact), deadline_ns,
                )
                candidates += dc
                edges += de
                deductions += dd
                exact += dx
                status in (:applied, :continue) || return finish(status)
                continue
            end
            _expired(deadline_ns) && return finish(:deadline)
            deductions < max_deductions || return finish(:deduction_limit)
            status, dc, de, dd, dx, _, _ = _step_relation_queue!(
                ws, mf, map, allow_weak, direction,
                Int(max_work - candidates - edges), Int(max_exact_work - exact), deadline_ns,
            )
            candidates += dc
            edges += de
            deductions += dd
            exact += dx
            status in (:applied, :continue) || return finish(status)
        end
        direction != 0 || break
        extra_applied = false
        if enable_roof_scc
            _expired(deadline_ns) && return finish(:deadline)
            deductions < max_deductions || return finish(:deduction_limit)
            rem_w = Int(max_work - candidates - edges)
            rem_ex = Int(max_exact_work - exact)
            ok_net, r_net, net, C_base, gw, ex_net = _build_implication_network(
                ws; max_work=rem_w, max_exact_work=rem_ex, deadline_ns=deadline_ns,
            )
            edges += gw
            exact += ex_net
            ok_net || return finish(r_net)
            ok_fl, r_fl, tf, fw, ex_fl = _dinic_max_flow!(
                net; max_work=Int(max_work - candidates - edges), max_exact_work=Int(max_exact_work - exact), deadline_ns=deadline_ns,
            )
            edges += fw
            exact += ex_fl
            ok_fl || return finish(r_fl)
            R_S, R_T, vw = _residual_reachability(net)
            _expired(deadline_ns) && return finish(:deadline)
            if candidates + edges + vw > Int(max_work)
                edges = Int(max_work) - candidates
                return finish(:work_limit)
            end
            edges += vw
            L_roof = C_base + tf
            all_active = Int[i for i in 1:length(s.labels) if st.fixed[i] == 2]
            ok_ext, r_ext, specs, vw_ext, ex_ext = _extract_roof_scc_specs(
                ws, all_active, net, L_roof, R_S, R_T;
                witness=witness, _prevalidated_witness=w_init, has_explicit_witness=(witness !== nothing), map=map,
                max_work=Int(max_work - candidates - edges),
                max_exact_work=Int(max_exact_work - exact),
                deadline_ns=deadline_ns,
            )
            edges += vw_ext
            exact += ex_ext
            ok_ext || return finish(r_ext)
            if !isempty(specs)
                flow_edges = _extract_flow_edges(net)
                rem_ded = Int(max_deductions) - deductions
                ok_com, r_com, _, contr_list, mv_scc, cw_scc, _, ded_trunc = _commit_roof_scc_specs!(
                    ws, specs, L_roof, tf, flow_edges;
                    max_fill=mf,
                    max_deductions=rem_ded,
                    charge_candidate_work=true,
                    max_work=Int(max_work - candidates - edges),
                    deadline_ns=deadline_ns,
                )
                edges += mv_scc
                candidates += cw_scc
                ok_com || return finish(r_com)
                if !isempty(contr_list)
                    deductions += length(contr_list)
                    extra_applied = true
                    ded_trunc && return finish(:deduction_limit)
                end
            end
        end
        extra_applied && continue
        if enable_probing
            for i in 1:length(s.labels)
                st.fixed[i] == 2 || continue
                _expired(deadline_ns) && return finish(:deadline)
                deductions < max_deductions || return finish(:deduction_limit)
                candidates < Int(max_work) - edges || return finish(:work_limit)
                candidates += 1
                ok_low, r_low, _, steps_low, v_low, _, ex_low = _run_trial_dominance_branch!(
                    ws, i, low_orig;
                    map=nothing, max_rounds=mr, max_trial_fixes=mtf,
                    max_work=Int(max_work - candidates - edges),
                    max_exact_work=Int(max_exact_work - exact),
                    deadline_ns=deadline_ns, scope_length=length(st.callers),
                )
                edges += v_low
                exact += ex_low
                ok_low || (r_low in (:deadline, :work_limit, :verification_limit) && return finish(r_low); continue)
                isempty(steps_low) && continue
                ok_high, r_high, _, steps_high, v_high, _, ex_high = _run_trial_dominance_branch!(
                    ws, i, 1;
                    map=nothing, max_rounds=mr, max_trial_fixes=mtf,
                    max_work=Int(max_work - candidates - edges),
                    max_exact_work=Int(max_exact_work - exact),
                    deadline_ns=deadline_ns, scope_length=length(st.callers),
                )
                edges += v_high
                exact += ex_high
                ok_high || (r_high in (:deadline, :work_limit, :verification_limit) && return finish(r_high); continue)
                isempty(steps_high) && continue
                high_idx = Dict{Int,Int}(steps_high[k].variable => k for k in eachindex(steps_high))
                for (k_low, bs_low) in enumerate(steps_low)
                    u = bs_low.variable
                    (u != i && st.fixed[u] == 2 && st.fixed[i] == 2) || continue
                    k_high = get(high_idx, u, 0)
                    k_high > 0 || continue
                    bs_high = steps_high[k_high]
                    bs_low.value != bs_high.value || continue
                    _contraction_fill(st, u, i) <= mf || continue
                    orig_σ = (bs_low.value == low_orig && bs_high.value == 1) ? 1 : -1
                    rel_step = _build_probing_pair_step_from_branches(
                        ws, u, i, orig_σ, low_orig,
                        Tuple(steps_low[1:k_low]), Tuple(steps_high[1:k_high]),
                    )
                    cd, fd, qd = _relation_deltas(ws, u, i, orig_σ)
                    rep_rel = _apply_reduction!(
                        ws, u, Int8(3), rel_step, cd, fd, qd;
                        max_work=Int(max_work - candidates - edges), deadline_ns=deadline_ns, precharged_visits=0,
                    )
                    edges += rep_rel.edge_visits
                    rep_rel.stop_reason === :applied || return finish(rep_rel.stop_reason)
                    deductions += 1
                    extra_applied = true
                    break
                end
                extra_applied && break
            end
        end
        extra_applied || break
    end
    return finish(:quiescent)
end

"""
    SchedulePassSummary

Per-pass execution summary recorded by [`schedule_reductions!`](@ref): `pass`
(`:dominance`, `:elimination`, `:star_triangle` or `:relations`), `stop_reason`,
examined `candidates`, `edge_visits`, committed `deductions`, reserved/executed
`exact_work`, `exact_fallbacks`, and new `fill_edges` added during the pass.
"""
struct SchedulePassSummary
    pass::Symbol
    stop_reason::Symbol
    candidates::Int
    edge_visits::Int
    deductions::Int
    exact_work::Int
    exact_fallbacks::Int
    fill_edges::Int
end

"""
    ScheduleReport

Bounded mixed-pass scheduling report returned by [`schedule_reductions!`](@ref).
Retains `generation`, `checkpoint`, `stop_reason` (`:quiescent`, `:work_limit`,
`:verification_limit`, `:deduction_limit`, `:deadline`, `:unsupported_arithmetic`,
`:fill_limit` or `:optional_pass_disabled`), total `candidates`, `edge_visits`,
`deductions`, `exact_work`, `exact_fallbacks`, `pending`, cumulative `totals`,
per-family deduction counts (`dominance_deductions`, `elimination_deductions`,
`star_triangle_deductions`, `relation_deductions`), total introduced `fill_edges`,
initial/residual graph sizes (`initial_variables`, `residual_variables`,
`initial_edges`, `residual_edges`), ordered `passes::Vector{SchedulePassSummary}`,
and `optional_passes_disabled`.
"""
struct ScheduleReport
    generation::Generation
    checkpoint::Checkpoint
    stop_reason::Symbol
    candidates::Int
    edge_visits::Int
    deductions::Int
    exact_work::Int
    exact_fallbacks::Int
    pending::Int
    totals::NamedTuple{(:candidates,:edge_visits,:exact_work),Tuple{Int,Int,Int}}
    dominance_deductions::Int
    elimination_deductions::Int
    star_triangle_deductions::Int
    relation_deductions::Int
    fill_edges::Int
    initial_variables::Int
    residual_variables::Int
    initial_edges::Int
    residual_edges::Int
    passes::Vector{SchedulePassSummary}
    optional_passes_disabled::Tuple{Vararg{Symbol}}
end
generation(r::ScheduleReport) = r.generation

function _has_fill_blocked_elim(ws::Workspace, b::Int, mf::Int)
    st = ws._state
    @inbounds for u in st.elim_deferred[b]
        if st.fixed[u] == 2 && st.degrees[u] == b - 1 && !st.elim_queued[b][u] &&
           (b < 4 || _is_quadratic_deg3(ws, u)) &&
           mf < st.elim_blocked_fill[b][u] < typemax(Int)
            return true
        end
    end
    return false
end

function _has_active_fill_blocked(
    ws::Workspace,
    enable_elimination::Bool,
    enable_star_triangle::Bool,
    enable_relations::Bool,
    mf::Int,
)
    st = ws._state
    if enable_elimination
        for b in 1:3
            _has_fill_blocked_elim(ws, b, mf) && return true
        end
    end
    enable_star_triangle && _has_fill_blocked_elim(ws, 4, mf) && return true
    if enable_relations
        @inbounds for u in st.rel_deferred
            if st.fixed[u] == 2 && st.degrees[u] >= 1 && !st.rel_queued[u] &&
               mf < st.rel_blocked_fill[u] < typemax(Int)
                return true
            end
        end
    end
    return false
end

function _has_star_candidate(ws::Workspace, mf::Int)
    st = ws._state
    q = st.elim_queues[4]
    idx = max(st.elim_heads[4], st.star_hint)
    @inbounds while idx <= length(q)
        u = q[idx]
        if st.fixed[u] == 2 && st.degrees[u] == 3 && _is_quadratic_deg3(ws, u)
            st.star_hint = idx
            return true
        end
        idx += 1
    end
    st.star_hint = idx
    return _next_deferred_elim(ws, 3, mf; min_bucket=4) != 0
end

function _has_rel_candidate(st::_Incremental, mf::Int, allow_weak::Bool)
    st.active_edges > 0 || return false
    idx = max(st.rel_head, st.rel_hint)
    @inbounds while idx <= length(st.rel_queue)
        u = q_u = st.rel_queue[idx]
        if st.fixed[u] == 2 && st.degrees[u] >= 1
            st.rel_hint = idx
            return true
        end
        idx += 1
    end
    st.rel_hint = idx
    return _next_deferred_rel(st, mf, allow_weak) != 0
end

function _disabled_optional_passes_with_work(
    ws::Workspace,
    enable_dominance::Bool,
    enable_elimination::Bool,
    enable_star_triangle::Bool,
    enable_relations::Bool,
    mf::Int,
    allow_weak_relations::Bool,
)
    st = ws._state
    out = Symbol[]
    if !enable_dominance && length(st.fixes) < length(st.fixed) && st.head <= length(st.queue)
        push!(out, :dominance)
    end
    if !enable_elimination && (_next_elim_bucket(st, 2) != 0 || _next_deferred_elim(ws, 2, mf) != 0)
        push!(out, :elimination)
    end
    if !enable_star_triangle && _has_star_candidate(ws, mf)
        push!(out, :star_triangle)
    end
    if !enable_relations && _has_rel_candidate(st, mf, allow_weak_relations)
        push!(out, :relations)
    end
    return Tuple(out)
end

"""
    schedule_reductions!(ws; map=nothing, enable_dominance=true,
                         enable_elimination=true, enable_relations=true,
                         enable_star_triangle=false, enable_blocks=false,
                         max_block_size=12, max_separator=2,
                         require_unique_blocks=false, allow_weak_dominance=false,
                         allow_weak_relations=false, allow_exact_fallback=true,
                         stop_on_disabled_optional=false, tie_break=:low,
                         max_fill=typemax(Int), max_total_fill=typemax(Int),
                         relation_work_budget=typemax(Int), max_work=typemax(Int),
                         max_deductions=typemax(Int), max_exact_work=typemax(Int),
                         deadline_ns=nothing)

Run a deterministic mixed exact reduction schedule on one shared [`Workspace`](@ref)
and [`Generation`](@ref) without alternating full QUBO↔Ising materializations.
Cheap dirty-neighborhood unary propagation (`:dominance`) and degree-`<= 2` local
elimination (`:elimination`) run first; heavier passes (`:star_triangle` at degree 3,
disabled by default, `:relations` bounded by `relation_work_budget` and
`max_fill` / `max_total_fill`, and `:block_elimination` when `enable_blocks=true`)
run only when cheap passes are quiescent, and immediately cascade back to cheap
passes whenever a reduction dirties a local neighborhood. Returns a [`ScheduleReport`](@ref).
"""
function schedule_reductions!(
    ws::Workspace;
    map::Union{Nothing,DomainGaugeMap}=nothing,
    enable_dominance::Bool=true,
    enable_elimination::Bool=true,
    enable_relations::Bool=true,
    enable_star_triangle::Bool=false,
    enable_blocks::Bool=false,
    max_block_size=12,
    max_separator=2,
    require_unique_blocks::Bool=false,
    allow_weak_dominance::Bool=false,
    allow_weak_relations::Bool=false,
    allow_exact_fallback::Bool=true,
    stop_on_disabled_optional::Bool=false,
    tie_break::Symbol=:low,
    max_fill=typemax(Int),
    max_total_fill=typemax(Int),
    relation_work_budget=typemax(Int),
    max_work=typemax(Int),
    max_deductions=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
)
    _limits(max_work, deadline_ns)
    _limits(max_deductions, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    _limits(max_fill, deadline_ns)
    _limits(max_total_fill, deadline_ns)
    _limits(relation_work_budget, deadline_ns)
    max_block_size isa Integer && !(max_block_size isa Bool) && 2 <= max_block_size <= _MAX_BLOCK_ELIMINATION_SIZE ||
        throw(ArgumentError("max_block_size must be an integer between 2 and $_MAX_BLOCK_ELIMINATION_SIZE"))
    max_separator isa Integer && !(max_separator isa Bool) && 0 <= max_separator <= 2 ||
        throw(ArgumentError("max_separator must be an integer between 0 and 2"))
    tie_break in (:low, :high) || throw(ArgumentError("tie_break must be :low or :high"))
    map === nothing || _validate_domain_map(ws, map)
    st = ws._state
    st.rules in (:dominance, :elimination, :relations, :mixed) ||
        throw(ArgumentError("schedule_reductions! requires Workspace(model; rules=:mixed), :dominance, :elimination or :relations"))
    mf_cap = Int(max_fill)
    mtf_cap = Int(max_total_fill)
    rel_budget = Int(relation_work_budget)
    mbs = Int(max_block_size)
    msep = Int(max_separator)
    candidates = edges = deductions = exact = exact_fallbacks = 0
    dom_ded = elim_ded = star_ded = rel_ded = 0
    total_fill = 0
    rel_work_used = 0
    passes = SchedulePassSummary[]
    eff_fill() = max(0, min(mf_cap, mtf_cap - total_fill))
    function pending_count()
        ef = eff_fill()
        p = enable_dominance ? (length(st.queue) - st.head + 1) : 0
        if enable_elimination
            for b in 1:3
                p += length(st.elim_queues[b]) - st.elim_heads[b] + 1
            end
            p += _count_deferred_elim(ws, 2, ef)
        end
        if enable_star_triangle
            p += length(st.elim_queues[4]) - st.elim_heads[4] + 1
            p += _count_deferred_elim(ws, 3, ef; min_bucket=4)
        end
        if enable_relations
            p += (length(st.rel_queue) - st.rel_head + 1) + _count_deferred_rel(st, ef, allow_weak_relations)
        end
        return p
    end
    function finish(reason, disabled=nothing)
        st.total_candidates += candidates
        st.total_edges += edges
        st.total_exact += exact
        n_init = length(ws._snapshot.labels)
        n_res = n_init - length(st.fixes)
        dis = disabled === nothing ?
            _disabled_optional_passes_with_work(
                ws, enable_dominance, enable_elimination, enable_star_triangle,
                enable_relations, eff_fill(), allow_weak_relations,
            ) : disabled
        return ScheduleReport(
            generation(ws),
            checkpoint(ws),
            reason,
            candidates,
            edges,
            deductions,
            exact,
            exact_fallbacks,
            pending_count(),
            (candidates=st.total_candidates, edge_visits=st.total_edges, exact_work=st.total_exact),
            dom_ded,
            elim_ded,
            star_ded,
            rel_ded,
            total_fill,
            n_init,
            n_res,
            st.initial_edges,
            st.active_edges,
            passes,
            dis,
        )
    end
    !enable_dominance && !enable_elimination && !enable_relations && !enable_star_triangle && !enable_blocks &&
        return finish(:optional_pass_disabled)
    direction = _direction(ws._snapshot)
    (direction == 0 && length(st.fixes) < length(st.fixed)) &&
        return finish(:unsupported_arithmetic)
    blocks_quiescent = !enable_blocks
    rejected_blocks = Set{Tuple{Vararg{Int}}}()
    block_fill_blocked = false
    while true
        ef = eff_fill()
        if enable_dominance && st.head <= length(st.queue)
            p_cand = p_edges = p_ded = p_exact = p_fb = 0
            p_reason = :quiescent
            while st.head <= length(st.queue)
                if deductions >= max_deductions
                    p_reason = :deduction_limit
                    break
                end
                status, dc, de, dd, dx, dfb = _step_dominance_queue!(
                    ws, direction, allow_weak_dominance,
                    Int(max_work - candidates - edges), Int(max_exact_work - exact), deadline_ns;
                    allow_exact_fallback,
                )
                candidates += dc; edges += de; deductions += dd; exact += dx; exact_fallbacks += dfb
                dom_ded += dd
                p_cand += dc; p_edges += de; p_ded += dd; p_exact += dx; p_fb += dfb
                if !(status in (:applied, :continue))
                    p_reason = status
                    break
                end
            end
            if p_ded > 0 && enable_blocks
                blocks_quiescent = false
                block_fill_blocked = false
                empty!(rejected_blocks)
            end
            push!(passes, SchedulePassSummary(:dominance, p_reason, p_cand, p_edges, p_ded, p_exact, p_fb, 0))
            p_reason === :quiescent || return finish(p_reason)
            continue
        elseif enable_elimination && (_next_elim_bucket(st, 2) != 0 || _next_deferred_elim(ws, 2, ef) != 0)
            p_cand = p_edges = p_ded = p_exact = p_fb = p_fill = 0
            p_reason = :quiescent
            while _next_elim_bucket(st, 2) != 0 || _next_deferred_elim(ws, 2, eff_fill()) != 0
                (enable_dominance && st.head <= length(st.queue) && p_ded > 0) && break
                if deductions >= max_deductions
                    p_reason = :deduction_limit
                    break
                end
                status, dc, de, dd, dx, dfb, dfill = _step_elimination_queue!(
                    ws, 2, eff_fill(), map, tie_break, direction,
                    Int(max_work - candidates - edges), Int(max_exact_work - exact), deadline_ns;
                    min_bucket=1, allow_exact_fallback,
                )
                candidates += dc; edges += de; deductions += dd; exact += dx; exact_fallbacks += dfb; total_fill += dfill
                elim_ded += dd
                p_cand += dc; p_edges += de; p_ded += dd; p_exact += dx; p_fb += dfb; p_fill += dfill
                if !(status in (:applied, :continue))
                    p_reason = status
                    break
                end
            end
            if p_ded > 0 && enable_blocks
                blocks_quiescent = false
                block_fill_blocked = false
                empty!(rejected_blocks)
            end
            push!(passes, SchedulePassSummary(:elimination, p_reason, p_cand, p_edges, p_ded, p_exact, p_fb, p_fill))
            p_reason === :quiescent || return finish(p_reason)
            continue
        elseif enable_star_triangle && (_next_elim_bucket(st, 3; min_bucket=4) != 0 || _next_deferred_elim(ws, 3, ef; min_bucket=4) != 0)
            p_cand = p_edges = p_ded = p_exact = p_fb = p_fill = 0
            p_reason = :quiescent
            while p_ded == 0 && (_next_elim_bucket(st, 3; min_bucket=4) != 0 || _next_deferred_elim(ws, 3, eff_fill(); min_bucket=4) != 0)
                if deductions >= max_deductions
                    p_reason = :deduction_limit
                    break
                end
                status, dc, de, dd, dx, dfb, dfill = _step_elimination_queue!(
                    ws, 3, eff_fill(), map, tie_break, direction,
                    Int(max_work - candidates - edges), Int(max_exact_work - exact), deadline_ns;
                    min_bucket=4, allow_exact_fallback,
                )
                candidates += dc; edges += de; deductions += dd; exact += dx; exact_fallbacks += dfb; total_fill += dfill
                star_ded += dd
                p_cand += dc; p_edges += de; p_ded += dd; p_exact += dx; p_fb += dfb; p_fill += dfill
                if !(status in (:applied, :continue))
                    p_reason = status
                    break
                end
            end
            if p_ded > 0 && enable_blocks
                blocks_quiescent = false
                block_fill_blocked = false
                empty!(rejected_blocks)
            end
            push!(passes, SchedulePassSummary(:star_triangle, p_reason, p_cand, p_edges, p_ded, p_exact, p_fb, p_fill))
            p_reason === :quiescent || return finish(p_reason)
            continue
        elseif enable_relations && (st.rel_head <= length(st.rel_queue) || _next_deferred_rel(st, ef, allow_weak_relations) != 0)
            p_cand = p_edges = p_ded = p_exact = p_fb = p_fill = 0
            p_reason = :quiescent
            while p_ded == 0 && (st.rel_head <= length(st.rel_queue) || _next_deferred_rel(st, eff_fill(), allow_weak_relations) != 0)
                if deductions >= max_deductions
                    p_reason = :deduction_limit
                    break
                end
                rem_rel_work = min(Int(max_work - candidates - edges), rel_budget - rel_work_used)
                status, dc, de, dd, dx, dfb, dfill = _step_relation_queue!(
                    ws, eff_fill(), map, allow_weak_relations, direction,
                    rem_rel_work, Int(max_exact_work - exact), deadline_ns;
                    allow_exact_fallback,
                )
                candidates += dc; edges += de; deductions += dd; exact += dx; exact_fallbacks += dfb; total_fill += dfill
                rel_work_used += dc + de
                rel_ded += dd
                p_cand += dc; p_edges += de; p_ded += dd; p_exact += dx; p_fb += dfb; p_fill += dfill
                if !(status in (:applied, :continue))
                    p_reason = status
                    break
                end
            end
            if p_ded > 0 && enable_blocks
                blocks_quiescent = false
                block_fill_blocked = false
                empty!(rejected_blocks)
            end
            push!(passes, SchedulePassSummary(:relations, p_reason, p_cand, p_edges, p_ded, p_exact, p_fb, p_fill))
            p_reason === :quiescent || return finish(p_reason)
            continue
        elseif enable_blocks && !blocks_quiescent
            if deductions >= max_deductions
                push!(passes, SchedulePassSummary(:block_elimination, :deduction_limit, 0, 0, 0, 0, 0, 0))
                return finish(:deduction_limit)
            end
            status, dc, de, dd, dx, dfb, dfill, fblocked = _step_block_elimination!(
                ws, mbs, msep, eff_fill(), map, tie_break, direction,
                Int(max_work - candidates - edges), Int(max_exact_work - exact),
                Int(max_deductions - deductions), deadline_ns;
                require_unique=require_unique_blocks, allow_exact_fallback=allow_exact_fallback,
                rejected_blocks=rejected_blocks,
            )
            candidates += dc; edges += de; deductions += dd; exact += dx; exact_fallbacks += dfb; total_fill += dfill
            elim_ded += dd
            fblocked && (block_fill_blocked = true)
            p_reason = status in (:applied, :none) ? :quiescent : status
            if dd > 0 || dc > 0 || p_reason !== :quiescent
                push!(passes, SchedulePassSummary(:block_elimination, p_reason, dc, de, dd, dx, dfb, dfill))
            end
            if status === :applied
                blocks_quiescent = false
                block_fill_blocked = false
                empty!(rejected_blocks)
            elseif status === :none
                blocks_quiescent = true
            else
                return finish(status)
            end
            continue
        else
            break
        end
    end
    (_has_active_fill_blocked(ws, enable_elimination, enable_star_triangle, enable_relations, eff_fill()) || block_fill_blocked) &&
        return finish(:fill_limit)
    disabled = _disabled_optional_passes_with_work(
        ws, enable_dominance, enable_elimination, enable_star_triangle,
        enable_relations, eff_fill(), allow_weak_relations,
    )
    (stop_on_disabled_optional && !isempty(disabled)) &&
        return finish(:optional_pass_disabled, disabled)
    return finish(:quiescent, disabled)
end

"""
    BudgetedFamilyRun

One reduction family's share of a [`schedule_budgeted!`](@ref) run: `family`
(`:cheap`, `:roof_duality`, `:submodular_cut`, `:maxcut`, `:blocks`, `:roof_scc`
or `:probing`), number of `calls`, wall-clock `time_s`, variables it removed
(`freed`) and the `stop_reason` of its last call.
"""
struct BudgetedFamilyRun
    family::Symbol
    calls::Int
    time_s::Float64
    freed::Int
    stop_reason::Symbol
end

"""
    BudgetedScheduleReport

Returned by [`schedule_budgeted!`](@ref): `stop_reason` (`:fixpoint` when every
family finished on the final workspace without removing a variable, `:solved` when
no free variable remains, or `:deadline` when `time_limit` expired first), number of
`passes`, wall-clock `elapsed_s`,
`initial_variables`, `residual_variables` and the per-family `families` in
schedule order.
"""
struct BudgetedScheduleReport
    generation::Generation
    stop_reason::Symbol
    passes::Int
    elapsed_s::Float64
    initial_variables::Int
    residual_variables::Int
    families::Vector{BudgetedFamilyRun}
end
generation(r::BudgetedScheduleReport) = r.generation

"""
    schedule_budgeted!(ws; time_limit, allow_weak=false, enable_probing=true,
                       max_block_size=12, probe_rounds=8, guaranteed_relation_work=75_000,
                       tie_break=:low, double_probe=false, contract_relations=false,
                       on_family=nothing)

Run every certified reduction family on `ws` under one wall-clock budget of
`time_limit` seconds, instead of caller-chosen size gates. The budget counts from
this call; building `ws` (snapshot import and integerization) happens before it
starts.

The cheap rules (dominance, low-degree and star-triangle elimination, pair
relations: [`schedule_reductions!`](@ref)) first reach a fixpoint whatever the
budget, with pair-relation search limited to `guaranteed_relation_work` work units.
So a small budget never does less than this floor, while relation search cannot run
for minutes on a dense model. `time_limit` is therefore a soft cutoff: the floor can
run past it. Within the budget, the cheap rules continue without the relation limit,
and the expensive families run in turn — roof duality, submodular cuts, Max-Cut,
block elimination (`max_block_size`), residual-SCC contraction and, when
`enable_probing`, coercive-order probing with `probe_rounds` trial rounds. Each of
these gets an equal share of the budget still left, so one slow family cannot
consume it all and time a fast family leaves passes to the next. The cheap rules
run again, with the next family's share, after every expensive family that removes
a variable. Passes repeat while some family has not finished on the current
workspace: a family runs again when its share ran out before it finished, or when
variables were removed after its last run. Every budgeted call shares the deadline,
so the schedule returns within a small margin of `time_limit` or of the end of the
cheap floor, whichever is later, and an interrupted call rolls back cleanly. On
large dense models, garbage collection of exact-arithmetic temporaries can still
stretch a call past its share.

`allow_weak=true` additionally applies weak dominance, weak relations and weak
submodular/Max-Cut reductions, which keep at least one optimum; exact elimination
may resolve ties in either mode. Returns a [`BudgetedScheduleReport`](@ref) with
per-family time and removed variables.

`double_probe` and `contract_relations` opt into the corresponding probing
operations; both default to false, preserving the original budgeted policy.
An optional `on_family(event)` function observes every completed family call.
The event includes `family`, `time_s`, `freed`, `stop_reason`, and public
`before_checkpoint`/`after_checkpoint` values. Callback time consumes the shared
scheduling budget but is excluded from the family's own time. Callback exceptions
propagate; already completed deductions are not rolled back. The callback must
not mutate the workspace. The default performs no callback/checkpoint work.
"""
function schedule_budgeted!(
    ws::Workspace;
    time_limit::Real,
    allow_weak::Bool=false,
    enable_probing::Bool=true,
    max_block_size=12,
    probe_rounds=8,
    guaranteed_relation_work=75_000,
    tie_break::Symbol=:low,
    double_probe::Bool=false,
    contract_relations::Bool=false,
    on_family=nothing,
)
    # Validate every option before any family can modify the workspace
    (time_limit isa Real && !(time_limit isa Bool) && isfinite(time_limit) && time_limit >= 0) ||
        throw(ArgumentError("time_limit must be a finite nonnegative number of seconds"))
    (probe_rounds isa Integer && !(probe_rounds isa Bool) && 0 <= probe_rounds <= typemax(Int)) ||
        throw(ArgumentError("probe_rounds must be a nonnegative machine-sized integer"))
    (max_block_size isa Integer && !(max_block_size isa Bool) && 2 <= max_block_size <= _MAX_BLOCK_ELIMINATION_SIZE) ||
        throw(ArgumentError("max_block_size must be an integer between 2 and $_MAX_BLOCK_ELIMINATION_SIZE"))
    (guaranteed_relation_work isa Integer && !(guaranteed_relation_work isa Bool) &&
     0 <= guaranteed_relation_work <= typemax(Int)) ||
        throw(ArgumentError("guaranteed_relation_work must be a nonnegative machine-sized integer"))
    tie_break in (:low, :high) || throw(ArgumentError("tie_break must be :low or :high"))
    (on_family === nothing || on_family isa Function) || throw(ArgumentError("on_family must be a function or nothing"))
    t0 = time_ns()
    # Saturate budgets too long to represent as a time_ns() deadline
    budget_ns = Float64(time_limit) * 1e9
    deadline = budget_ns >= Float64(typemax(UInt64) - t0) ? typemax(UInt64) : t0 + round(UInt64, budget_ns)
    st = ws._state
    free_count() = count(==(Int8(2)), st.fixed)
    n0 = free_count()
    order = [:roof_duality, :submodular_cut, :maxcut, :blocks, :roof_scc]
    enable_probing && push!(order, :probing)
    stats = Dict{Symbol,BudgetedFamilyRun}()
    # Free variables each family left behind, and whether it stopped before finishing
    left = Dict{Symbol,Int}()
    cut = Dict{Symbol,Bool}()
    function run_family!(family::Symbol, family_deadline::UInt64; relation_work_budget=typemax(Int))
        before = free_count()
        before_checkpoint = on_family === nothing ? nothing : checkpoint(ws)
        t = time_ns()
        rep = if family === :cheap
            schedule_reductions!(
                ws;
                enable_star_triangle=true, allow_weak_dominance=allow_weak, allow_weak_relations=allow_weak,
                tie_break, relation_work_budget, deadline_ns=family_deadline,
            )
        elseif family === :blocks
            # Block elimination alone; the cheap cascade that follows is counted as :cheap
            schedule_reductions!(
                ws;
                enable_dominance=false, enable_elimination=false, enable_relations=false,
                enable_blocks=true, max_block_size, tie_break, deadline_ns=family_deadline,
            )
        elseif family === :roof_duality || family === :roof_scc
            apply_roof_duality!(ws; contract_scc=(family === :roof_scc), deadline_ns=family_deadline)
        elseif family === :submodular_cut
            apply_submodular_cut!(ws; allow_weak, tie_break, deadline_ns=family_deadline)
        elseif family === :maxcut
            apply_maxcut!(ws; allow_weak, deadline_ns=family_deadline)
        else
            probe_variables!(ws; order=:coercive, max_rounds=probe_rounds,
                             double_probe, contract_relations, deadline_ns=family_deadline)
        end
        freed = before - free_count()
        elapsed_s = (time_ns() - t) / 1e9
        prev = get(stats, family, BudgetedFamilyRun(family, 0, 0.0, 0, :none))
        stats[family] = BudgetedFamilyRun(family, prev.calls + 1, prev.time_s + elapsed_s,
                                          prev.freed + freed, rep.stop_reason)
        left[family] = free_count()
        # The cheap floor's relation limit leaves relation search to the budgeted passes
        cut[family] = rep.stop_reason === :deadline || (family === :cheap && rep.stop_reason === :work_limit)
        on_family === nothing || on_family((; family, time_s=elapsed_s, freed,
            stop_reason=rep.stop_reason, before_checkpoint, after_checkpoint=checkpoint(ws)))
        return freed
    end
    # A family has not finished on the current workspace if it never ran, its deadline
    # cut it short, or variables were removed after its last run
    unfinished(f) = !haskey(left, f) || cut[f] || free_count() < left[f]
    passes = 0
    stop = :fixpoint
    while free_count() > 0
        # The cheap floor runs whatever the budget
        if passes > 0 && _expired(deadline)
            stop = :deadline
            break
        end
        (unfinished(:cheap) || any(unfinished, order)) || break
        passes += 1
        passes == 1 && run_family!(:cheap, typemax(UInt64); relation_work_budget=guaranteed_relation_work)
        # Within the budget the cheap rules (uncapped relation search after the floor)
        # take an equal share like every other family
        active = filter(unfinished, [:cheap; order])
        for (k, family) in enumerate(active)
            free_count() == 0 && break
            # Compare against the same clock reading before subtracting: the deadline is unsigned
            now = time_ns()
            now >= deadline && break
            share = (deadline - now) ÷ UInt64(length(active) - k + 1)
            freed = run_family!(family, now + share)
            # Re-run the cheap rules after any expensive family that removed a variable,
            # with the share the next family would get
            if family !== :cheap && freed > 0 && free_count() > 0
                now = time_ns()
                now >= deadline && break
                run_family!(:cheap, now + (deadline - now) ÷ UInt64(length(active) - k + 1))
            end
        end
    end
    free_count() == 0 && (stop = :solved)
    families = BudgetedFamilyRun[stats[f] for f in (:cheap, order...) if haskey(stats, f)]
    return BudgetedScheduleReport(generation(ws), stop, passes, (time_ns() - t0) / 1e9, n0, free_count(), families)
end

"""
    PhaseAccounting

Per-phase work, exact-arithmetic, fallback, allocation and wall-time accounting
for one preprocessing lifecycle boundary (`:conversion_import`, `:discovery`,
`:arithmetic_fallback`, `:verification`, `:export`, `:reconstruction`,
`:rollback_replay`).
"""
struct PhaseAccounting
    phase::Symbol
    stop_reason::Symbol
    work_units::Int
    exact_work::Int
    exact_fallbacks::Int
    bytes_allocated::Int
    elapsed_ns::UInt64
end

"""
    PipelineAccounting

Complete end-to-end accounting across all seven preprocessing lifecycle phases
(`conversion_import`, `discovery`, `arithmetic_fallback`, `verification`,
`export_phase`, `reconstruction`, `rollback_replay`), together with initial and
residual graph dimensions (`initial_variables`, `residual_variables`,
`initial_edges`, `residual_edges`), introduced `fill_edges`, `verified`
certificate status, and the underlying `report` ([`ScheduleReport`](@ref),
[`PropagationReport`](@ref) or [`IdentityReport`](@ref)).
"""
struct PipelineAccounting
    generation::Generation
    rules::Symbol
    stop_reason::Symbol
    initial_variables::Int
    residual_variables::Int
    initial_edges::Int
    residual_edges::Int
    fill_edges::Int
    conversion_import::PhaseAccounting
    discovery::PhaseAccounting
    arithmetic_fallback::PhaseAccounting
    verification::PhaseAccounting
    export_phase::PhaseAccounting
    reconstruction::PhaseAccounting
    rollback_replay::PhaseAccounting
    report::Union{Nothing,ScheduleReport,PropagationReport,IdentityReport}
    verified::Bool
end
generation(a::PipelineAccounting) = a.generation

"""
    audit_pipeline!(model_or_ws; rules=:mixed, domain=nothing, gauge=nothing,
                    residual_state=nothing, exercise_rollback_replay=true,
                    max_work=typemax(Int), max_exact_work=typemax(Int),
                    deadline_ns=nothing, kwargs...)

Execute and account for all seven preprocessing lifecycle phases
(`conversion_import`, `discovery`, `arithmetic_fallback`, `verification`,
`export_phase`, `reconstruction`, `rollback_replay`) under shared `max_work`,
`max_exact_work` and `deadline_ns` budgets. Returns `(ws, PipelineAccounting)`.
"""
function audit_pipeline!(
    model_or_ws;
    rules::Symbol=:mixed,
    domain::Union{Nothing,Symbol}=nothing,
    gauge=nothing,
    residual_state=nothing,
    exercise_rollback_replay::Bool=true,
    max_work=typemax(Int),
    max_exact_work=typemax(Int),
    deadline_ns=nothing,
    kwargs...,
)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    rem_work = Int(max_work)
    rem_exact = Int(max_exact_work)
    zero_phase(p, r=:not_run) = PhaseAccounting(p, r, 0, 0, 0, 0, UInt64(0))

    # 1. Conversion / import phase
    t0 = time_ns()
    ws = nothing
    map = nothing
    import_units = 0
    import_reason = :applied
    import_bytes = @allocated begin
        if _expired(deadline_ns)
            import_reason = :deadline
        else
            import_units = model_or_ws isa Workspace ?
                (length(model_or_ws._snapshot.labels) + model_or_ws._state.initial_edges + 1) :
                (QT.dimension(model_or_ws) + length(QT.quadratic_terms(model_or_ws)) + 1)
            if import_units > rem_work
                import_reason = :work_limit
            else
                ws = model_or_ws isa Workspace ? model_or_ws : Workspace(model_or_ws; rules)
                if domain !== nothing || gauge !== nothing
                    dom = something(domain, _domain_symbol(ws._snapshot.domain))
                    map = domain_map(ws; domain=dom, gauge)
                    import_units += length(ws._snapshot.labels)
                end
            end
        end
    end
    import_ns = time_ns() - t0
    if import_reason !== :applied
        gen = ws === nothing ? Generation(uuid4(), uuid4()) : generation(ws)
        conv_ph = PhaseAccounting(:conversion_import, import_reason, 0, 0, 0, import_bytes, import_ns)
        return ws, PipelineAccounting(
            gen, rules, import_reason, 0, 0, 0, 0, 0,
            conv_ph, zero_phase(:discovery), zero_phase(:arithmetic_fallback),
            zero_phase(:verification), zero_phase(:export), zero_phase(:reconstruction),
            zero_phase(:rollback_replay), nothing, false,
        )
    end
    rem_work = max(0, rem_work - import_units)
    conv_ph = PhaseAccounting(:conversion_import, :applied, import_units, 0, 0, import_bytes, import_ns)

    # 2. Rollback / replay phase (at clean root before discovery if requested)
    t_rr0 = time_ns()
    rr_units = 0
    rr_reason = :applied
    rr_bytes = @allocated begin
        if exercise_rollback_replay && isempty(ws._state.fixes) && length(ws._snapshot.labels) >= 2
            l1, l2 = ws._snapshot.labels[1], ws._snapshot.labels[2]
            low = ws._snapshot.domain === QT.BoolDomain ? 0 : -1
            for (op, lbl) in ((:assume, l1), (:assume, l2), (:unfix, l1), (:unfix, l2))
                r_op = op === :assume ?
                    assume!(ws, lbl, low; max_work=max(0, rem_work - rr_units), deadline_ns) :
                    unfix!(ws, lbl; max_work=max(0, rem_work - rr_units), deadline_ns)
                rr_units += r_op.edge_visits + 1
                if r_op.stop_reason !== :applied
                    rr_reason = r_op.stop_reason
                    rollback!(ws, _checkpoint_at(ws, 0))
                    break
                end
            end
        end
    end
    rr_ns = time_ns() - t_rr0
    rem_work = max(0, rem_work - rr_units)
    if rr_reason !== :applied
        n_init = length(ws._snapshot.labels)
        n_res = n_init - length(ws._state.fixes)
        rr_ph = PhaseAccounting(:rollback_replay, rr_reason, rr_units, 0, 0, rr_bytes, rr_ns)
        return ws, PipelineAccounting(
            generation(ws), ws._state.rules, rr_reason,
            n_init, n_res, ws._state.initial_edges, ws._state.active_edges, 0,
            conv_ph, zero_phase(:discovery), zero_phase(:arithmetic_fallback),
            zero_phase(:verification), zero_phase(:export), zero_phase(:reconstruction),
            rr_ph, nothing, false,
        )
    end

    # 3. Discovery & arithmetic fallback phases
    t_d0 = time_ns()
    rep = nothing
    d_bytes = @allocated begin
        rep = if ws._state.rules === :mixed
            schedule_reductions!(ws; map, max_work=rem_work, max_exact_work=rem_exact, deadline_ns, kwargs...)
        elseif ws._state.rules === :dominance
            propagate!(ws; map, max_work=rem_work, max_exact_work=rem_exact, deadline_ns, kwargs...)
        elseif ws._state.rules === :elimination
            eliminate_low_degree!(ws; map, max_work=rem_work, max_exact_work=rem_exact, deadline_ns, kwargs...)
        elseif ws._state.rules === :relations
            contract_relations!(ws; map, max_work=rem_work, max_exact_work=rem_exact, deadline_ns, kwargs...)
        else
            IdentityReport(generation(ws), :identity, :quiescent, 0, 0)
        end
    end
    d_ns = time_ns() - t_d0
    d_units = rep isa IdentityReport ? 0 : (rep.candidates + rep.edge_visits)
    d_exact = rep isa IdentityReport ? 0 : rep.exact_work
    d_fb = rep isa ScheduleReport ? rep.exact_fallbacks : 0
    d_fill = rep isa ScheduleReport ? rep.fill_edges : 0
    rem_work = max(0, rem_work - d_units)
    rem_exact = max(0, rem_exact - d_exact)
    disc_ph = PhaseAccounting(:discovery, rep.stop_reason, d_units, d_exact, d_fb, d_bytes, d_ns)
    fb_ph = PhaseAccounting(:arithmetic_fallback, rep.stop_reason, d_exact, d_exact, d_fb, 0, UInt64(0))

    # Exercise post-discovery LIFO checkpoint + rollback if any free variable remains
    if exercise_rollback_replay && rr_reason === :applied
        free_idx = findfirst(==(2), ws._state.fixed)
        if free_idx !== nothing && rem_work > ws._state.degrees[free_idx]
            t_rr1 = time_ns()
            rr_b2 = @allocated begin
                cp_post = checkpoint(ws)
                low = ws._snapshot.domain === QT.BoolDomain ? 0 : -1
                r_post = assume!(ws, ws._snapshot.labels[free_idx], low; max_work=rem_work, deadline_ns)
                rr_units += r_post.edge_visits + 1
                rem_work = max(0, rem_work - (r_post.edge_visits + 1))
                rollback!(ws, cp_post; report=true)
                rr_units += ws._state.degrees[free_idx] + 1
                rem_work = max(0, rem_work - (ws._state.degrees[free_idx] + 1))
            end
            rr_bytes += rr_b2
            rr_ns += (time_ns() - t_rr1)
        end
    end
    rr_ph = PhaseAccounting(:rollback_replay, rr_reason, rr_units, 0, 0, rr_bytes, rr_ns)

    # 4. Verification phase
    t_v0 = time_ns()
    ver_valid = true
    ver_units = 0
    ver_reason = :verified
    ver_bytes = @allocated begin
        cert = export_certificate(ws; map)
        if cert !== nothing
            vres = verify_certificate(ws, cert; map, max_work=rem_work, deadline_ns)
            ver_units = vres.term_visits
            ver_valid = vres.valid
            ver_reason = vres.stop_reason
        end
    end
    ver_ns = time_ns() - t_v0
    rem_work = max(0, rem_work - ver_units)
    ver_ph = PhaseAccounting(:verification, ver_reason, ver_units, ver_units, 0, ver_bytes, ver_ns)

    # 5. Export phase
    t_e0 = time_ns()
    exported = nothing
    exp_units = length(ws._snapshot.labels) + ws._state.active_edges + 1
    exp_reason = :certified
    exp_bytes = @allocated begin
        if _expired(deadline_ns) || exp_units > rem_work
            exp_reason = _expired(deadline_ns) ? :deadline : :work_limit
        else
            ctype = (isempty(ws._state.fixes) && map === nothing) ? Float64 : _Exact
            exported = materialize(ws; coefficient_type=ctype, map)
            export_model(exported)
        end
    end
    exp_ns = time_ns() - t_e0
    exp_ph = PhaseAccounting(:export, exp_reason, exp_reason === :certified ? exp_units : 0, 0, 0, exp_bytes, exp_ns)
    exp_reason === :certified && (rem_work = max(0, rem_work - exp_units))

    # 6. Reconstruction phase
    t_r0 = time_ns()
    rec_units = length(ws._snapshot.labels) + ws._state.initial_edges + 1
    rec_reason = :reconstructed
    rec_bytes = @allocated begin
        if exported === nothing || _expired(deadline_ns) || rec_units > rem_work
            rec_reason = exported === nothing ? :not_run : (_expired(deadline_ns) ? :deadline : :work_limit)
            rec_units = 0
        else
            n_free = length(ws._snapshot.labels) - length(ws._state.fixes)
            target_dom = map === nothing ? _domain_symbol(ws._snapshot.domain) : map.target_domain
            low_t = target_dom === :bool ? 0 : -1
            y_state = residual_state === nothing ? fill(low_t, n_free) : residual_state
            rec = reconstruct(exported, y_state)
            rec_reason = rec.energy.finite ? :reconstructed : :nonfinite_energy
        end
    end
    rec_ns = time_ns() - t_r0
    rec_ph = PhaseAccounting(:reconstruction, rec_reason, rec_units, 0, 0, rec_bytes, rec_ns)

    n_init = length(ws._snapshot.labels)
    n_res = n_init - length(ws._state.fixes)
    overall_reason = !ver_valid ? ver_reason :
                     exp_reason !== :certified ? exp_reason :
                     !(rec_reason in (:reconstructed, :not_run)) ? rec_reason :
                     rep.stop_reason
    return ws, PipelineAccounting(
        generation(ws),
        ws._state.rules,
        overall_reason,
        n_init,
        n_res,
        ws._state.initial_edges,
        ws._state.active_edges,
        d_fill,
        conv_ph,
        disc_ph,
        fb_ph,
        ver_ph,
        exp_ph,
        rec_ph,
        rr_ph,
        rep,
        ver_valid,
    )
end

function _resolve_relation_index(st::_Incremental, i::Int)
    curr = i
    orig_σ = 1
    while st.fixed[curr] == 3
        pos = st.entries[curr]
        pos > 0 || throw(ArgumentError("missing trail entry for relation-contracted variable"))
        entry = st.trail[pos]::_UndoReduction
        step = entry.proof::Union{RelationStep,MaxCutStep}
        orig_σ *= step.orig_sign
        curr = step.representative
    end
    return curr, orig_σ
end

"""
    relation_map(ws; map=nothing)
    relation_map(ws, label; map=nothing)

Read-only query returning the current representative label and relative parity
sign (`rep_label => sign` with `sign in (-1, 1)`) induced by active
[`RelationStep`](@ref) contractions on `ws`, without mutating or path-compressing
trail state during exploratory branches. With one argument `ws`, returns an
owned `Vector{Pair{V,Int}}` in original variable order; with `(ws, label)`,
resolves a single original variable in ``O(\\text{chain depth})`` work. When
`map::DomainGaugeMap` is supplied, the parity sign is expressed in `map`'s
gauged coordinate system.
"""
function relation_map(ws::Workspace; map::Union{Nothing,DomainGaugeMap}=nothing)
    map === nothing || _validate_domain_map(ws, map; full=true)
    s, st = ws._snapshot, ws._state
    labels = original_variables(ws)
    V = s.label_type
    out = Vector{Pair{V,Int}}(undef, length(labels))
    for i in eachindex(labels)
        rep, orig_σ = _resolve_relation_index(st, i)
        σ = map === nothing ? orig_σ : (map.gauge[i] * map.gauge[rep] * orig_σ)
        out[i] = labels[rep] => σ
    end
    return out
end

function relation_map(ws::Workspace, label; map::Union{Nothing,DomainGaugeMap}=nothing)
    map === nothing || _validate_domain_map(ws, map)
    i = _variable(ws, label)
    s, st = ws._snapshot, ws._state
    rep, orig_σ = _resolve_relation_index(st, i)
    σ = map === nothing ? orig_σ : (map.gauge[i] * map.gauge[rep] * orig_σ)
    rep_label = _owned_labels(s.label_type[s.labels[rep]])[1]
    return rep_label => σ
end

"""
    apply_weak_batch!(ws, candidates; map=nothing, atomic=false,
                      max_work=typemax(Int), max_exact_work=typemax(Int),
                      deadline_ns=nothing)

Sequentially validate and apply a collection of candidate weak restrictions
(`label => value` pairs or `label` entries) against the evolving conditioned
residual of `ws`. Because weak persistency is not closed under simultaneous
application, each candidate is re-certified after earlier candidates update the
residual. When `atomic=true`, any rejected candidate rolls back the entire batch
to its entry checkpoint.
"""
function apply_weak_batch!(ws::Workspace, candidates;
                           map::Union{Nothing,DomainGaugeMap}=nothing,
                           atomic::Bool=false,
                           max_work=typemax(Int), max_exact_work=typemax(Int), deadline_ns=nothing)
    _limits(max_work, deadline_ns)
    _limits(max_exact_work, deadline_ns)
    map === nothing || _validate_domain_map(ws, map)
    entry_cp = checkpoint(ws)
    applied = 0
    rejected = 0
    total_visits = 0
    last_reason = :applied
    for item in candidates
        label, val = item isa Pair ? (item.first, item.second) : (item, nothing)
        rep = apply_dominance!(
            ws, label; value=val, map, allow_weak=true,
            max_work=max_work - total_visits, max_exact_work, deadline_ns,
        )
        total_visits += rep.edge_visits
        if rep.stop_reason === :applied
            applied += 1
        else
            rejected += 1
            last_reason = rep.stop_reason
            if atomic || rep.stop_reason in (:work_limit, :verification_limit, :deadline)
                atomic && rollback!(ws, entry_cp)
                return (
                    applied=atomic ? 0 : applied,
                    rejected=rejected,
                    stop_reason=last_reason,
                    edge_visits=total_visits,
                )
            end
        end
    end
    return (
        applied=applied,
        rejected=rejected,
        stop_reason=rejected == 0 ? :applied : last_reason,
        edge_visits=total_visits,
    )
end

"""
    deductions(ws; since=nothing)

Return owned original-label/value pairs for certified constant-fixing deductions,
optionally added after a valid ancestor checkpoint. Scan only fixing records in
that range; queue-only history and the source graph are not scanned. Caller
assumptions remain available separately through `assumptions`/`changes`, and
structural reductions (`RelationStep`, `EliminationStep`) are included in
[`reductions`](@ref).
"""
function deductions(ws::Workspace;since=nothing)
    since === nothing || _validate_checkpoint(ws,since)
    start = since === nothing ? 1 : since._fix_depth+1
    st,s = ws._state,ws._snapshot
    entries = (st.trail[st.fixes[k]] for k in start:length(st.fixes))
    return [_owned_labels([s.labels[e.index]])[1]=>e.value for e in entries if e isa _UndoFix && e.proof !== nothing]
end

"""
    reductions(ws; since=nothing)

Return owned proof records ([`DominanceStep`](@ref), [`RelationStep`](@ref),
[`EliminationStep`](@ref), [`ProbingStep`](@ref)) in application order for all
certified reductions committed on `ws`, optionally added after a valid ancestor
checkpoint `since`.
"""
function reductions(ws::Workspace; since=nothing)
    since === nothing || _validate_checkpoint(ws, since)
    start = since === nothing ? 1 : since._fix_depth + 1
    st = ws._state
    dict = IdDict()
    out = _ProofRecord[]
    prev_raw = nothing
    prev_copy = nothing
    for k in start:length(st.fixes)
        s = st.trail[st.fixes[k]].proof
        s === nothing && continue
        c = _copy_proof_step(s, dict, prev_raw, prev_copy)
        push!(out, c)
        prev_raw = s
        prev_copy = c
    end
    return out
end

function _proof_steps(ws::Workspace; map::Union{Nothing,DomainGaugeMap}=nothing)
    dict = IdDict()
    raw_vec = _ProofRecord[]
    prev_raw = nothing
    prev_copy = nothing
    for p in ws._state.fixes
        s = ws._state.trail[p].proof
        s === nothing && continue
        c = _copy_proof_step(s, dict, prev_raw, prev_copy)
        push!(raw_vec, c)
        prev_raw = s
        prev_copy = c
    end
    raw = Tuple(raw_vec)
    map === nothing && return raw
    return _transport_steps(ws, _caller_scope(ws), raw, nothing, map)
end

function _export_certificate(ws::Workspace,source::_Snapshot;map::Union{Nothing,DomainGaugeMap}=nothing)
    ws._state.proof_count == 0 && return nothing
    owned_map = map === nothing ? nothing : deepcopy(map)
    return DominanceCertificate(generation(ws),checkpoint(ws),_caller_scope(ws),
                                _proof_steps(ws;map=owned_map),source,owned_map)
end

"""
    export_certificate(ws; map=nothing)

Explicitly capture the complete owned reduction chain and caller scope
(optionally transported into `map::DomainGaugeMap`), or return `nothing` in
constant-size work if no certified reduction exists. Verify with
`verify_certificate`; applicability requires the captured current trail tip.
No inference, solver dispatch or residual materialization occurs here.
"""
function export_certificate(ws::Workspace; map::Union{Nothing,DomainGaugeMap}=nothing)
    map === nothing || _validate_domain_map(ws, map; full=true)
    ws._state.proof_count == 0 && return nothing
    source = deepcopy(ws._snapshot)
    _validate_label_copy(ws._snapshot.labels,source.labels)
    return _export_certificate(ws,source;map)
end
