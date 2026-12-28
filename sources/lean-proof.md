# Where the Lean proofs differ from `proof.md`

The Lean proofs follow `proof.md` unless a section below says otherwise. Section numbers are those of
`proof.md`. Module names are files in `UnimodularTrafficBudgetsForExactRepair/`.

## Entropy (Section 1, `Entropy.lean`)

Random variables are functions on a finite set with positive weights. Entropy uses the natural
logarithm, and the bounds are divided by `log q` when they are applied to a code (`code_bounds` in
`Necessity.lean`). A conditional entropy is a difference of two entropies.

## Ordered repair inequality (Section 1.1, `OrderedRepair.lean`)

The induction on `r` is stated with a conditioning variable `Z` from the start. `proof.md` applies the
inequality to each conditional law and averages. The Lean proof does not use conditional laws. It
enlarges the finite set and the variable `Z`. One node at a time, `exists_copy` adds a copy that is
conditionally independent given the word of the node and `Z`. The induction in `ordered_repair` derives
the three bounds of Lemma 3 from `exists_extension`, `condEnt_chain` and `condEnt_le_messages`. The next
step of the induction uses the enlarged `Z`.

## Subset inequality (Section 1.2, `Necessity.lean`)

The words outside `T` are the conditioning variable `Z`, so no value of them is fixed. The two
orders of `T` are the usual order and its dual.

## Integral rounding (Section 3, `Rounding.lean`)

Vertices of polytopes are not used. For a totally unimodular incidence matrix,
`exists_integral_rounding` and `exists_rounding` show directly that every real vector has an integral
vector whose entries and group sums lie between the floor and the ceiling of the original ones. The proof
moves the vector along a direction that keeps the integral entries and sums fixed until another
one becomes integral. If there is no such direction, a square submatrix with determinant 1 or -1 shows
that the vector is integral.

## Peeling (Section 3.2, `Rounding.lean` and `Sufficiency.lean`)

`exists_balanced_sets` uses the bounds `l_T` and `l_T + 1` with `l_T = ⌊a(T)/R⌋`, where `proof.md` uses the
floor and the ceiling. Each step rounds `a'/ρ` with `exists_rounding`, and the bounds for the
remaining vector follow from the rounding.

## Rational data (Section 3.3, `Sufficiency.lean`)

Choose a common denominator D for the rational storage caps, traffic caps and file rate F.
The witnesses a and R may still be irrational. By `exists_mult_near_int`, take a further
multiple N = kD and integers z_i within δ of N a_i, simultaneously for all i.
In `exists_integral_data` the new layer count is R′ = ∑ z_i − NF. This integer preserves the
file identity exactly, and |R′ − NR| ≤ nδ by summing the storage errors.

For a group T and index r, the change in the scaled traffic expression is at most
r nδ + r(r+1)nδ/2. The proof chooses δ small enough that this bound and (n+1)δ are
both below one for every r ≤ n. A violation of an integral bound would have size at least
one. Thus 0 ≤ z_i ≤ Nα_i, z_i ≤ R′ and the group inequalities all hold after rounding.

## The "if" half of (ii) (Section 3.1, `Sufficiency.lean`)

The solution `x` is not written as a convex combination of vertices. For a large block length `N`, the
integers `⌊N a_i⌋` and `⌈N R⌉` satisfy the conditions for the budgets `N·B_T`, and the integral case
gives a code. If `∑ ⌊N a_i⌋ < ⌈N R⌉`, the code with one file and no storage meets the requirement.
The loss in file size is at most `n + 1`, which is at most `N ε`.

## The obstruction (Section 4, `Obstruction.lean`)

The argument is the one in `proof.md`. In place of the matrix `M`, the proofs use the property that a
vector is zero if it vanishes where `x` does and has sum zero over each selected group. For
`x(V) = 1`, two nodes `i₀` and `i₁` in the support lie in the same selected groups, and the
difference of their unit vectors contradicts this property.
