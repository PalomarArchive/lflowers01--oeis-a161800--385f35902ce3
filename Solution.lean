/-
Copyright 2026 Lucas Daniel Flowers

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import A161800.Defs
public import A161800.Theta3
public import A161800.ExpEuler
public import A161800.Quadrasection
public import A161800.Audit

/-!
# Solution: Paul D. Hanna's `p`-Adic Divisor-Exponential Conjectures (OEIS A161800-A161804)

This top-level module re-exports the shared definitions in `A161800.Defs` together with the
thirteen target theorems proved in `A161800.ExpEuler` and `A161800.Quadrasection` (supported by
`A161800.Theta3` and `A161800.Audit`), and proves the fourteenth `comparator.json` target
declaration `hanna_cluster_initial_values` (`28` concrete prefix values across `OEIS A161800`,
`A161803`, and `A161804`) matching `Challenge.lean`:

* Re-exported Theorem 2 (`theta_and_base_series_exists_unique`) establishes existence and
  single-valuedness (`∃!`) in `ℤ⟦q⟧` for all four base series (`θ_3`, `Θ_2`, `ψ`, and `S_sq`)
  together with the formal exponential characterizations (`IsIntExpOfLogCoeffs`) for `ψ`
  (`OEIS A002129`) and `S_sq` (`OEIS A162552`, the coefficients of `(x S_sq'(x)) / S_sq(x)`).
* Re-exported Theorems 3, 5, and 11 establish the five conjectures recorded by Paul D. Hanna (`2`
  in `OEIS A161800` and `3` in `OEIS A161804`, with no earlier proof identified in our prior-art
  search), while Theorems 6, 9, and 10 establish explicit Euler products for `A`, `F`, and `M_3`
  and the residue-2 vanishing and `R_0, R_1, R_3` polynomial syzygies for `OEIS A161803`.
-/

@[expose] public section

namespace OeisA161800

open scoped PowerSeries.WithPiTopology

private theorem coeff_squaresSeries_le_eight :
    ∀ d ≤ 8, squaresSeries.coeff d = (if Nat.sqrt d * Nat.sqrt d = d then 1 else 0) := by
  have hfin : ∀ d ≤ 8,
      (∑ i ∈ Finset.range 4, (if d = i ^ 2 then (1 : ℤ) else 0)) =
        (if hasSqRootLe d d then (1 : ℤ) else 0) := by decide
  intro d hd
  have hsum := coeff_of_hasSum_X_pow isSquaresSeries_squaresSeries (d := d) (Finset.range 4)
    fun i hi => by
      rw [Finset.mem_range]
      by_contra hge
      have hi4 : 4 ≤ i := by omega
      have h16 : 16 ≤ i * i := Nat.mul_le_mul hi4 hi4
      rw [sq] at hi
      omega
  rw [hsum, ← isNatSq_eq_sqrt_ite, isNatSq, ← hfin d hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_X_pow]

/-- 14. Selected concrete OEIS prefix values (`28` values: `0..13` of `A161800`, `0..7` of
`A161803`, and `0..5` of `A161804`) and non-vacuity checks. -/
theorem hanna_cluster_initial_values :
    (a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 0 ∧ a 3 = 0 ∧
      a 4 = -6 ∧ a 5 = -16 ∧ a 6 = 0 ∧ a 7 = 0 ∧
      a 8 = -8 ∧ a 9 = 18 ∧ a 10 = 0 ∧ a 11 = 0 ∧
      a 12 = 112 ∧ a 13 = 176) ∧
    (a161803 0 = 1 ∧ a161803 1 = 2 ∧ a161803 2 = 0 ∧ a161803 3 = -2 ∧
      a161803 4 = 6 ∧ a161803 5 = 12 ∧ a161803 6 = 0 ∧ a161803 7 = -8) ∧
    (a161804 0 = 1 ∧ a161804 1 = 3 ∧ a161804 2 = 3 ∧
      a161804 3 = 12 ∧ a161804 4 = 30 ∧ a161804 5 = 27) := by
  have hA_ode :=
    ((hasSum_ratExpTerm_ratLogSeries_iff_ode
      (fun n => (hannaLogCoeff n : ℚ)) (toRatPowerSeries hannaSeries)).mp
        isHannaA161800Series_hannaSeries).2
  have h803_spec : IsHannaA161803Series hannaA161803Series :=
    Classical.epsilon_spec hanna_a161803_quadrasections.1.exists
  obtain ⟨h803_0_rat, h803_ode⟩ :=
    (hasSum_ratExpTerm_ratLogSeries_iff_ode
      (fun n => (unitLogDerivCoeff squaresSeries n * (2 * (a006519 n : ℤ)) : ℚ))
      (toRatPowerSeries hannaA161803Series)).mp h803_spec
  have h803_0 : PowerSeries.constantCoeff hannaA161803Series = 1 :=
    Int.cast_injective
      ((toRatPowerSeries_constantCoeff hannaA161803Series).symm.trans
        (h803_0_rat.trans Int.cast_one.symm))
  have h804_ode :=
    ((hasSum_ratExpTerm_ratLogSeries_iff_ode
      (fun n => (a002129 n * (3 * (a038500 n : ℤ)) : ℚ))
      (toRatPowerSeries hannaA161804Series)).mp
        isHannaA161804Series_hannaA161804Series).2
  exact hanna_cluster_initial_values_of_ode
    constantCoeff_hannaSeries hA_ode
    h803_0 h803_ode coeff_squaresSeries_le_eight
    constantCoeff_hannaA161804Series h804_ode

end OeisA161800
