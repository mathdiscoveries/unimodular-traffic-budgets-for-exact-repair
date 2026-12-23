# Formalization status

**Compared theorems proved: 7 of 7. External hypotheses: 0.**

The library and `Solution.lean` contain no `sorry` and no `native_decide`. `Challenge.lean` holds the
7 statements with intentional `sorry` placeholders. Every proof depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. No theorem assumes an outside result.

## Status of the compared theorems

| # | Theorem | Status | Module |
|---|---|---|---|
| 1 | `group_budget_iff_totallyUnimodular` | proved | `Main` |
| 2 | `totallyUnimodular_iff_achievable_iff_conditions` | proved | `Main` |
| 3 | `integral_data_layers` | proved | `Sufficiency` |
| 4 | `rational_data_layers` | proved | `Sufficiency` |
| 5 | `exists_rational_not_achievable` | proved | `Obstruction` |
| 6 | `conditions_of_achievable` | proved | `Necessity` |
| 7 | `layerSuperposition_exists_and_measures` | proved | `Layers` |

## Not formalized

Every claim of the main theorem is formalized. The written proof also reports finite checks by a program
on families with three and four nodes. The proof does not depend on them, and they are not formalized.

The theorem does not determine the achievable budgets when the incidence matrix is not totally
unimodular. No theorem here states them.
