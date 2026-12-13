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

/-!
# Quadrasection, Parametric Equivalence & Trisection Proofs (`OEIS A161800`–`A161804`)

This module joins `A161800.Theta3` and `A161800.ExpEuler` to prove the nine structural target
theorems (`Theorems 2, 3, 4, 5, 6, 7, 9, 10, 11` of `Challenge.lean`) for Paul D. Hanna's 2-adic
and 3-adic divisor-exponential series:

* `theta_and_base_series_exists_unique`: existence and single-valuedness (`∃!`) in `ℤ⟦q⟧` for all
  four base series (`θ_3`, `Θ_2`, `ψ`, and `S_sq`), together with the formal exponential
  characterizations (`IsIntExpOfLogCoeffs`) for `ψ` (`OEIS A002129`) and `S_sq` (`OEIS A162552`).
* `hanna_four_section_and_euler_products`, `hanna_conjecture_mod4_vanishing`,
  `hanna_quadrasection_units`, and `hanna_conjecture_quadrasection_ratio`: exact 4-section
  factorization `A(q) = F(q^4) * θ_3(q)` (via direct logarithmic-derivative comparison) proving the
  two conjectures recorded by Hanna in `OEIS A161800` (with no earlier proof identified in our
  prior-art search) and giving `Q_0 = F * θ_3` (`OEIS A161801`), `Q_1 = F * Θ_2` (`OEIS A161802`),
  and ratio `OEIS A127392`.
* `hanna_parametric_2adic_iff`: necessary and sufficient condition `c 0 = 2 ∧ c 1 = 4` for the
  rational 2-adic parametric family `IsParam2AdicExp c`.
* `hanna_a161803_quadrasections`: existence and single-valuedness (`∃!`) for Hanna's defining
  `OEIS A161803` series, together with residue-2 vanishing `a161803 (4 * n + 2) = 0`,
  `a161803 3 = -2`, and polynomial quadrasection syzygies among `R_0, R_1, R_3` proved here.
* `hanna_a161804_exists_unique_and_dissection` and `hanna_a161804_trisection_conjectures`:
  explicit `ψ`-dissection `A_{161804}(q) = M_3(q^3) * ψ(q)^3` proved here and proof of the three
  trisection eta-quotient conjectures recorded by Hanna in `OEIS A161804` (`OEIS A132977`,
  `A132978`, `A092848`; no earlier proof identified in our prior-art search).

*Classical credits:* Theta triple-product specializations are due to Jacobi (1829) and `ψ`
trisection / cubic AGM identities to Ramanujan (Berndt, *Ramanujan's Notebooks, Part III*, Entry 25;
Fine, 1988, Eq. 34.3); no priority is claimed for those classical identities.
-/

@[expose] public section

namespace OeisA161800

open scoped PowerSeries.WithPiTopology

-- ============================================================================
-- Section 1. Base Series Bridge & Sectioning Extraction Helpers
-- ============================================================================

/-- 2. Existence and single-valuedness (`∃!`) in `ℤ⟦q⟧` for all four base series (`θ_3`, `Θ_2`,
`ψ`, and `S_sq`), together with the formal exponential characterizations (`IsIntExpOfLogCoeffs`)
for `ψ` (`OEIS A002129`) and `S_sq` (`OEIS A162552`, the coefficients of `(x S_sq'(x)) / S_sq(x)`). -/
theorem theta_and_base_series_exists_unique :
    (∃! T : PowerSeries ℤ, IsTheta3Series T) ∧
      (∃! T : PowerSeries ℤ, IsTheta2NormSeries T) ∧
      (∃! P : PowerSeries ℤ, IsPsiSeries P) ∧
      (∃! S : PowerSeries ℤ, IsSquaresSeries S) ∧
      IsIntExpOfLogCoeffs (fun n => (a002129 n : ℚ)) psiSeries ∧
      IsIntExpOfLogCoeffs (fun n => (unitLogDerivCoeff squaresSeries n : ℚ)) squaresSeries :=
  ⟨theta3Series_exists_unique,
    theta2NormSeries_exists_unique,
    psiSeries_exists_unique,
    squaresSeries_exists_unique,
    (isIntExpOfLogCoeffs_int_iff a002129 psiSeries).mpr
      ⟨constantCoeff_psiSeries, fun n hn => unitLogDerivCoeff_psiSeries n hn⟩,
    isIntExpOfLogCoeffs_unitLogDerivCoeff squaresSeries constantCoeff_squaresSeries⟩

private theorem eq_of_unitLogDerivCoeff_eq {f g : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    (heq : ∀ n ≥ 1, unitLogDerivCoeff f n = unitLogDerivCoeff g n) : f = g := by
  have hf_exp : IsIntExpOfLogCoeffs (fun n => (unitLogDerivCoeff g n : ℚ)) f :=
    (isIntExpOfLogCoeffs_int_iff (unitLogDerivCoeff g) f).mpr ⟨hf, heq⟩
  have hg_exp : IsIntExpOfLogCoeffs (fun n => (unitLogDerivCoeff g n : ℚ)) g :=
    isIntExpOfLogCoeffs_unitLogDerivCoeff g hg
  exact (existsUnique_of_isIntExpOfLogCoeffs hg_exp).unique hf_exp hg_exp

private theorem map_expand_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {K : ℕ} (hK : K ≠ 0) (f : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.expand K hK f) =
      PowerSeries.expand K hK (PowerSeries.map φ f) := by
  ext d
  rw [PowerSeries.coeff_map, PowerSeries.coeff_expand K hK, PowerSeries.coeff_expand K hK]
  split_ifs <;> simp

private theorem coeff_X_pow_mul_expand {R : Type*} [CommRing R] {K : ℕ} (hK : K ≠ 0)
    {r : ℕ} (hr : r < K) (G : PowerSeries R) (d : ℕ) :
    ((PowerSeries.X : PowerSeries R) ^ r * PowerSeries.expand K hK G).coeff d =
      if d % K = r then G.coeff (d / K) else 0 := by
  have hKpos : 0 < K := Nat.pos_of_ne_zero hK
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_expand K hK]
  rcases le_or_gt r d with hrd | hrd
  · rw [ite_eq_left hrd]
    by_cases hdvd : K ∣ d - r
    · obtain ⟨q, hq⟩ := hdvd
      have hd : d = K * q + r := by omega
      have hmod : d % K = r := by
        rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hdiv1 : (d - r) / K = q := by
        rw [hq, Nat.mul_div_cancel_left q hKpos]
      have hdiv2 : d / K = q := by
        rw [hd, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hr, Nat.add_zero]
      rw [ite_eq_left ⟨q, hq⟩, ite_eq_left hmod, hdiv1, hdiv2]
    · have hmod : d % K ≠ r := by
        intro hm
        apply hdvd
        refine ⟨d / K, ?_⟩
        have hdivmod := Nat.div_add_mod d K
        omega
      rw [ite_eq_right hdvd, ite_eq_right hmod]
  · have hnotle : ¬ r ≤ d := by omega
    have hmod : d % K ≠ r := by
      rw [Nat.mod_eq_of_lt (lt_trans hrd hr)]
      omega
    rw [ite_eq_right hnotle, ite_eq_right hmod]

private theorem coeff_expand_eq_mod {R : Type*} [CommRing R] {K : ℕ} (hK : K ≠ 0)
    (G : PowerSeries R) (d : ℕ) :
    (PowerSeries.expand K hK G).coeff d = if d % K = 0 then G.coeff (d / K) else 0 := by
  simpa using coeff_X_pow_mul_expand hK (Nat.pos_of_ne_zero hK) G d

private theorem coeff_X_mul_expand_eq_mod {R : Type*} [CommRing R] {K : ℕ} (hK : K ≠ 0)
    (h1 : 1 < K) (G : PowerSeries R) (d : ℕ) :
    ((PowerSeries.X : PowerSeries R) * PowerSeries.expand K hK G).coeff d =
      if d % K = 1 then G.coeff (d / K) else 0 := by
  simpa using coeff_X_pow_mul_expand hK h1 G d

private theorem four_section_two_terms {R : Type*} [CommRing R] {H A0 A1 : PowerSeries R}
    (hH : H = PowerSeries.expand 4 (Nat.succ_ne_zero 3) A0 +
      PowerSeries.X * PowerSeries.expand 4 (Nat.succ_ne_zero 3) A1) :
    (PowerSeries.mk fun n => H.coeff (4 * n)) = A0 ∧
      (PowerSeries.mk fun n => H.coeff (4 * n + 1)) = A1 ∧
      ∀ d : ℕ, (d % 4 = 2 ∨ d % 4 = 3) → H.coeff d = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    rw [PowerSeries.coeff_mk, hH, map_add, coeff_expand_eq_mod,
      coeff_X_mul_expand_eq_mod _ (by decide)]
    have hm0 : (4 * n) % 4 = 0 := by omega
    have hm1 : (4 * n) % 4 ≠ 1 := by omega
    have hdiv : (4 * n) / 4 = n := by omega
    rw [ite_eq_left hm0, ite_eq_right hm1, hdiv, add_zero]
  · ext n
    rw [PowerSeries.coeff_mk, hH, map_add, coeff_expand_eq_mod,
      coeff_X_mul_expand_eq_mod _ (by decide)]
    have hm0 : (4 * n + 1) % 4 ≠ 0 := by omega
    have hm1 : (4 * n + 1) % 4 = 1 := by omega
    have hdiv : (4 * n + 1) / 4 = n := by omega
    rw [ite_eq_right hm0, ite_eq_left hm1, hdiv, zero_add]
  · intro d hd
    rw [hH, map_add, coeff_expand_eq_mod, coeff_X_mul_expand_eq_mod _ (by decide)]
    have hm0 : d % 4 ≠ 0 := by omega
    have hm1 : d % 4 ≠ 1 := by omega
    rw [ite_eq_right hm0, ite_eq_right hm1, add_zero]

private theorem eq_expand_four_of_mod4_vanishing {R : Type*} [CommRing R] (E : PowerSeries R)
    (hvan : ∀ n : ℕ, E.coeff (4 * n + 2) = 0 ∧ E.coeff (4 * n + 3) = 0) :
    E = PowerSeries.expand 4 (Nat.succ_ne_zero 3) (PowerSeries.mk fun n => E.coeff (4 * n)) +
      PowerSeries.X *
        PowerSeries.expand 4 (Nat.succ_ne_zero 3) (PowerSeries.mk fun n => E.coeff (4 * n + 1)) := by
  ext d
  rw [map_add, coeff_expand_eq_mod, coeff_X_mul_expand_eq_mod _ (by decide)]
  have hmod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have hm1 : d % 4 ≠ 1 := by omega
    have hd : 4 * (d / 4) = d := by omega
    rw [ite_eq_left hm, ite_eq_right hm1, add_zero, PowerSeries.coeff_mk, hd]
  · have hm0 : d % 4 ≠ 0 := by omega
    have hd : 4 * (d / 4) + 1 = d := by omega
    rw [ite_eq_right hm0, ite_eq_left hm, zero_add, PowerSeries.coeff_mk, hd]
  · have hm0 : d % 4 ≠ 0 := by omega
    have hm1 : d % 4 ≠ 1 := by omega
    rw [ite_eq_right hm0, ite_eq_right hm1, add_zero]
    have hd : d = 4 * (d / 4) + 2 := by omega
    rw [hd]
    exact (hvan (d / 4)).1
  · have hm0 : d % 4 ≠ 0 := by omega
    have hm1 : d % 4 ≠ 1 := by omega
    rw [ite_eq_right hm0, ite_eq_right hm1, add_zero]
    have hd : d = 4 * (d / 4) + 3 := by omega
    rw [hd]
    exact (hvan (d / 4)).2

-- ============================================================================
-- Section 2. OEIS A161800 Dissection & Parametric 2-Adic Equivalence
-- ============================================================================

private theorem unitLogDerivCoeff_theta3Series_four_mul (k : ℕ) :
    unitLogDerivCoeff theta3Series (4 * k) =
      2 * (∑ d ∈ (4 * k).divisors, (d : ℤ)) -
        10 * (∑ d ∈ (2 * k).divisors, (d : ℤ)) +
        8 * (∑ d ∈ k.divisors, (d : ℤ)) := by
  have hd4 : 2 ∣ 4 * k := ⟨2 * k, by omega⟩
  have hd2 : 2 ∣ 2 * k := ⟨k, by omega⟩
  have hdiv4 : 4 * k / 2 = 2 * k := by omega
  have hdiv2 : 2 * k / 2 = k := by omega
  have h1 := unitLogDerivCoeff_theta3Series (4 * k)
  rw [ite_eq_left hd4, hdiv4] at h1
  have h2 := a002129_eq_sum_divisors_sub (4 * k)
  rw [ite_eq_left hd4, hdiv4] at h2
  have h3 := a002129_eq_sum_divisors_sub (2 * k)
  rw [ite_eq_left hd2, hdiv2] at h3
  linarith

private theorem factorization_two_of_mod4_eq_two {n : ℕ} (hn : n % 4 = 2) :
    n.factorization 2 = 1 := by
  have hn_eq : n = 2 ^ 1 * (n / 2) := by omega
  have hm_nd2 : ¬ 2 ∣ n / 2 := by omega
  rw [hn_eq]
  exact factorization_prime_pow_mul_of_not_dvd Nat.prime_two 1 hm_nd2

theorem hannaSeries_eq_expand_mul_theta3Series :
    hannaSeries =
      PowerSeries.expand 4 (Nat.succ_ne_zero 3) commonFactorFSeries * theta3Series := by
  have hexp0 : PowerSeries.constantCoeff
      (PowerSeries.expand 4 (Nat.succ_ne_zero 3) commonFactorFSeries) = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_commonFactorFSeries]
  have hrhs0 : PowerSeries.constantCoeff
      (PowerSeries.expand 4 (Nat.succ_ne_zero 3) commonFactorFSeries * theta3Series) = 1 := by
    rw [map_mul, hexp0, constantCoeff_theta3Series, mul_one]
  refine eq_of_unitLogDerivCoeff_eq constantCoeff_hannaSeries hrhs0 fun n hn => ?_
  rw [unitLogDerivCoeff_hannaSeries hn, unitLogDerivCoeff_mul hexp0 constantCoeff_theta3Series,
    unitLogDerivCoeff_expand constantCoeff_commonFactorFSeries 4 (Nat.succ_ne_zero 3) n]
  have hmod : n % 4 = 0 ∨ n % 2 = 1 ∨ n % 4 = 2 := by omega
  rcases hmod with hm0 | hodd | hm2
  · have hdvd : 4 ∣ n := Nat.dvd_of_mod_eq_zero hm0
    set k := n / 4
    have hn_eq : n = 4 * k := by omega
    have hk : 1 ≤ k := by omega
    rw [ite_eq_left hdvd, hn_eq]
    push_cast
    rw [four_mul_unitLogDerivCoeff_commonFactorFSeries hk,
      unitLogDerivCoeff_theta3Series_four_mul k]
    ring
  · have hnd4 : ¬ 4 ∣ n := by omega
    have hfac : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    rw [ite_eq_right hnd4, zero_add, unitLogDerivCoeff_theta3Series_of_odd hodd,
      hannaLogCoeff, a006519, hfac]
    simp only [pow_zero, Nat.cast_one]
    ring
  · have hnd4 : ¬ 4 ∣ n := by omega
    have hfac : n.factorization 2 = 1 := factorization_two_of_mod4_eq_two hm2
    rw [ite_eq_right hnd4, zero_add, unitLogDerivCoeff_theta3Series_of_mod4_eq_two hm2,
      hannaLogCoeff, a006519, hfac]
    simp only [pow_one, Nat.cast_ofNat]
    ring

private theorem hannaSeries_quadrasection_split :
    hannaSeries =
      PowerSeries.expand 4 (Nat.succ_ne_zero 3) (commonFactorFSeries * theta3Series) +
        PowerSeries.X *
          PowerSeries.expand 4 (Nat.succ_ne_zero 3) (commonFactorFSeries * theta2NormSeries) := by
  conv_lhs => rw [hannaSeries_eq_expand_mul_theta3Series, theta3Series_eq_quadrasection]
  rw [map_mul, map_mul]
  ring

theorem Q0_eq_commonFactorFSeries_mul_theta3Series :
    Q0 = commonFactorFSeries * theta3Series :=
  (four_section_two_terms hannaSeries_quadrasection_split).1

theorem Q1_eq_commonFactorFSeries_mul_theta2NormSeries :
    Q1 = commonFactorFSeries * theta2NormSeries :=
  (four_section_two_terms hannaSeries_quadrasection_split).2.1

/-- 3. Modulo-4 vanishing conjecture recorded by Paul D. Hanna in `OEIS A161800` (Jul 19, 2009;
no earlier proof identified in our prior-art search): `a(n) = 0` whenever `n ≡ 2` or
`3 (mod 4)`. -/
theorem hanna_conjecture_mod4_vanishing (n : ℕ) (h : n % 4 = 2 ∨ n % 4 = 3) :
    a n = 0 :=
  (four_section_two_terms hannaSeries_quadrasection_split).2.2 n h

/-- 4. Unit property of `Q_0(q)` and `θ_3(q)` in `ℤ⟦q⟧` (`constantCoeff = 1`). -/
theorem hanna_quadrasection_units :
    IsUnit Q0 ∧ IsUnit theta3Series := by
  refine ⟨?_, isUnit_theta3Series⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, Q0_eq_commonFactorFSeries_mul_theta3Series, map_mul,
    constantCoeff_commonFactorFSeries, constantCoeff_theta3Series, mul_one]
  exact isUnit_one

/-- 5. Quadrasection ratio conjecture recorded by Paul D. Hanna in `OEIS A161800` (Jul 19, 2009;
no earlier proof identified in our prior-art search):
`Q_1(q) / Q_0(q) = (q^(-1/4) θ_2(q)) / θ_3(q)` in `ℤ⟦q⟧` (`OEIS A127392`). -/
theorem hanna_conjecture_quadrasection_ratio
    (uQ uT : (PowerSeries ℤ)ˣ)
    (huQ : (uQ : PowerSeries ℤ) = Q0)
    (huT : (uT : PowerSeries ℤ) = theta3Series) :
    Q1 * ((uQ⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      theta2NormSeries * ((uT⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  have huQ_inv : Q0 * ((uQ⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
    rw [← huQ, Units.mul_inv]
  have huT_inv : theta3Series * ((uT⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
    rw [← huT, Units.mul_inv]
  have hcross : Q1 * theta3Series = Q0 * theta2NormSeries := by
    rw [Q1_eq_commonFactorFSeries_mul_theta2NormSeries,
      Q0_eq_commonFactorFSeries_mul_theta3Series]
    ring
  calc
    Q1 * ((uQ⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
        = Q1 * ((uQ⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
            (theta3Series * ((uT⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) := by
          rw [huT_inv, mul_one]
    _ = (Q1 * theta3Series) * ((uQ⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          ((uT⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by ring
    _ = (Q0 * theta2NormSeries) * ((uQ⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          ((uT⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by rw [hcross]
    _ = theta2NormSeries * (Q0 * ((uQ⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) *
          ((uT⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by ring
    _ = theta2NormSeries * ((uT⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
          rw [huQ_inv, mul_one]

/-- 6. Exact 4-section factorization `A(q) = F(q^4) θ_3(q)` with `Q_0 = F * θ_3` (`OEIS A161801`)
and `Q_1 = F * Θ_2` (`OEIS A161802`), plus closed infinite Euler products for `A(q)` and `F(X)`. -/
theorem hanna_four_section_and_euler_products :
    HasProd (fun k : ℕ => eulerFactor (k + 1) (hannaEulerExp (k + 1))) hannaSeries ∧
      ∃! F : PowerSeries ℤ,
        PowerSeries.constantCoeff F = 1 ∧
          HasProd
            (fun k : ℕ => (1 - PowerSeries.X ^ (k + 1) : PowerSeries ℤ) ^ commonFactorFExp (k + 1))
            F ∧
          hannaSeries = PowerSeries.expand 4 (Nat.succ_ne_zero 3) F * theta3Series ∧
          Q0 = F * theta3Series ∧
          Q1 = F * theta2NormSeries :=
  ⟨hasProd_hannaSeries,
    ⟨commonFactorFSeries,
      ⟨constantCoeff_commonFactorFSeries,
        hasProd_commonFactorFSeries,
        hannaSeries_eq_expand_mul_theta3Series,
        Q0_eq_commonFactorFSeries_mul_theta3Series,
        Q1_eq_commonFactorFSeries_mul_theta2NormSeries⟩,
      fun _ hF => hF.2.1.unique hasProd_commonFactorFSeries⟩⟩

/-- 7. Parametric 2-adic Equivalence Theorem: for any `c : ℕ → ℚ`, the unique `E ∈ ℚ⟦q⟧` solving
`IsParam2AdicExp c E` satisfies `a_c(4n + 2) = a_c(4n + 3) = 0` and
`Q_{1, c} * θ_3 = Q_{0, c} * Θ_2` if and only if `c 0 = 2 ∧ c 1 = 4` (`c a` arbitrary for `a ≥ 2`). -/
theorem hanna_parametric_2adic_iff (c : ℕ → ℚ) :
    (∃! E : PowerSeries ℚ, IsParam2AdicExp c E) ∧
      ∀ E : PowerSeries ℚ, IsParam2AdicExp c E →
        (((∀ n : ℕ, E.coeff (4 * n + 2) = 0 ∧ E.coeff (4 * n + 3) = 0) ∧
            (PowerSeries.mk fun n => E.coeff (4 * n + 1)) * toRatPowerSeries theta3Series =
              (PowerSeries.mk fun n => E.coeff (4 * n)) * toRatPowerSeries theta2NormSeries) ↔
          (c 0 = 2 ∧ c 1 = 4)) := by
  refine ⟨existsUnique_hasSum_ratExpTerm (fun n => (a002129 n : ℚ) * c (n.factorization 2)), ?_⟩
  intro E hE
  let cSeq : ℕ → ℚ := fun n => (a002129 n : ℚ) * c (n.factorization 2)
  have hE0 : PowerSeries.constantCoeff E = 1 := constantCoeff_of_hasSum_ratExpTerm hE
  have hE_eq : E = (PowerSeries.exp ℚ).subst (ratLogSeries cSeq) :=
    (hasSum_ratExpTerm_ratLogSeries_iff cSeq E).mp hE
  have hE_log : ∀ n ≥ 1, unitLogDerivCoeffR E n = cSeq n := by
    intro n hn
    rw [hE_eq, unitLogDerivCoeffR_exp_subst_ratLogSeries, ite_eq_right (by omega)]
  let T3Q : PowerSeries ℚ := toRatPowerSeries theta3Series
  let T2Q : PowerSeries ℚ := toRatPowerSeries theta2NormSeries
  have hT3Q0 : PowerSeries.constantCoeff T3Q = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_theta3Series, map_one]
  have hT3Q_log : ∀ n : ℕ, unitLogDerivCoeffR T3Q n = (unitLogDerivCoeff theta3Series n : ℚ) := by
    intro n
    simpa [T3Q] using
      (map_unitLogDerivCoeffR (Int.castRingHom ℚ) constantCoeff_theta3Series n).symm
  have hT3Q_quad : T3Q = PowerSeries.expand 4 (Nat.succ_ne_zero 3) T3Q +
      PowerSeries.X * PowerSeries.expand 4 (Nat.succ_ne_zero 3) T2Q := by
    have h := congrArg toRatPowerSeries theta3Series_eq_quadrasection
    simpa [T3Q, T2Q, map_add, map_mul, PowerSeries.map_X, map_expand_eq] using h
  constructor
  · rintro ⟨hvan, hratio⟩
    let Q0E : PowerSeries ℚ := PowerSeries.mk fun n => E.coeff (4 * n)
    let Q1E : PowerSeries ℚ := PowerSeries.mk fun n => E.coeff (4 * n + 1)
    let F : PowerSeries ℚ := Q0E * PowerSeries.invOfUnit T3Q 1
    have hT3Q_u : PowerSeries.constantCoeff T3Q = ((1 : ℚˣ) : ℚ) := hT3Q0
    have hinv : T3Q * PowerSeries.invOfUnit T3Q 1 = 1 := PowerSeries.mul_invOfUnit T3Q 1 hT3Q_u
    have hinv0 : PowerSeries.constantCoeff (PowerSeries.invOfUnit T3Q 1) = 1 := by
      have hc := congrArg PowerSeries.constantCoeff hinv
      rwa [map_mul, hT3Q0, one_mul] at hc
    have hQ0E0 : PowerSeries.constantCoeff Q0E = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Nat.mul_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hE0]
    have hF0 : PowerSeries.constantCoeff F = 1 := by
      dsimp [F]; rw [map_mul, hQ0E0, hinv0, mul_one]
    have hFT3 : F * T3Q = Q0E := by
      dsimp [F]; rw [mul_assoc, PowerSeries.invOfUnit_mul T3Q 1 hT3Q_u, mul_one]
    have hFT2 : F * T2Q = Q1E := by
      calc
        F * T2Q = F * T2Q * (T3Q * PowerSeries.invOfUnit T3Q 1) := by rw [hinv, mul_one]
        _ = ((F * T3Q) * T2Q) * PowerSeries.invOfUnit T3Q 1 := by ring
        _ = (Q1E * T3Q) * PowerSeries.invOfUnit T3Q 1 := by rw [hFT3, ← hratio]
        _ = Q1E * (T3Q * PowerSeries.invOfUnit T3Q 1) := by ring
        _ = Q1E := by rw [hinv, mul_one]
    have hEF : E = PowerSeries.expand 4 (Nat.succ_ne_zero 3) F * T3Q := by
      calc
        E = PowerSeries.expand 4 (Nat.succ_ne_zero 3) (F * T3Q) +
              PowerSeries.X * PowerSeries.expand 4 (Nat.succ_ne_zero 3) (F * T2Q) := by
            simpa [Q0E, Q1E, hFT3, hFT2] using eq_expand_four_of_mod4_vanishing E hvan
        _ = PowerSeries.expand 4 (Nat.succ_ne_zero 3) F *
              (PowerSeries.expand 4 (Nat.succ_ne_zero 3) T3Q +
                PowerSeries.X * PowerSeries.expand 4 (Nat.succ_ne_zero 3) T2Q) := by
            simp only [map_mul]; ring
        _ = PowerSeries.expand 4 (Nat.succ_ne_zero 3) F * T3Q := by
            rw [← hT3Q_quad]
    have hexpF0 : PowerSeries.constantCoeff (PowerSeries.expand 4 (Nat.succ_ne_zero 3) F) = 1 := by
      rw [PowerSeries.constantCoeff_expand, hF0]
    have h1 := congrArg (fun S => unitLogDerivCoeffR S 1) hEF
    rw [hE_log 1 (by decide), unitLogDerivCoeffR_mul hexpF0 hT3Q0 1,
      unitLogDerivCoeffR_expand_of_not_dvd (Nat.succ_ne_zero 3) hF0 (by decide), zero_add,
      hT3Q_log 1, unitLogDerivCoeff_theta3Series_of_odd rfl] at h1
    have ha1 : a002129 1 = 1 := by decide
    have hf1 : (1 : ℕ).factorization 2 = 0 := by simp
    dsimp [cSeq] at h1
    rw [ha1, hf1] at h1
    push_cast at h1
    have h2 := congrArg (fun S => unitLogDerivCoeffR S 2) hEF
    rw [hE_log 2 (by decide), unitLogDerivCoeffR_mul hexpF0 hT3Q0 2,
      unitLogDerivCoeffR_expand_of_not_dvd (Nat.succ_ne_zero 3) hF0 (by decide), zero_add,
      hT3Q_log 2, unitLogDerivCoeff_theta3Series_of_mod4_eq_two rfl] at h2
    have ha2 : a002129 2 = -1 := by decide
    have hf2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    dsimp [cSeq] at h2
    rw [ha2, hf2] at h2
    push_cast at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hc0, hc1⟩
    have hoff : ∀ n ≥ 1, ¬ (4 ∣ n) → unitLogDerivCoeffR E n = unitLogDerivCoeffR T3Q n := by
      intro n hn hnd4
      rw [hE_log n hn, hT3Q_log n]
      dsimp [cSeq]
      have hmod : n % 2 = 1 ∨ n % 4 = 2 := by omega
      rcases hmod with hodd | hm2
      · have hfac : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
        rw [hfac, hc0, unitLogDerivCoeff_theta3Series_of_odd hodd]
        push_cast; ring
      · have hfac : n.factorization 2 = 1 := factorization_two_of_mod4_eq_two hm2
        rw [hfac, hc1, unitLogDerivCoeff_theta3Series_of_mod4_eq_two hm2]
        push_cast; ring
    obtain ⟨F, ⟨_, hEF⟩, _⟩ :=
      (unitLogDerivCoeffR_eq_off_dvd_iff_existsUnique_expand_mul
        (Nat.succ_ne_zero 3) hE0 hT3Q0).mp hoff
    have hsplit : E =
        PowerSeries.expand 4 (Nat.succ_ne_zero 3) (F * T3Q) +
          PowerSeries.X * PowerSeries.expand 4 (Nat.succ_ne_zero 3) (F * T2Q) := by
      conv_lhs => rw [hEF, hT3Q_quad]
      rw [map_mul, map_mul]
      ring
    obtain ⟨hQ0, hQ1, hvan⟩ := four_section_two_terms hsplit
    refine ⟨fun n => ⟨hvan (4 * n + 2) (by omega), hvan (4 * n + 3) (by omega)⟩, ?_⟩
    rw [hQ0, hQ1]
    ring

-- ============================================================================
-- Section 3. Sister 2-Adic Sequence OEIS A161803 Quadrasections
-- ============================================================================

private theorem four_section_zero_one_three {H A0 A1 A3 : PowerSeries ℤ}
    (hH : H = PowerSeries.expand 4 (Nat.succ_ne_zero 3) A0 +
      PowerSeries.X * PowerSeries.expand 4 (Nat.succ_ne_zero 3) A1 +
      PowerSeries.X ^ 3 * PowerSeries.expand 4 (Nat.succ_ne_zero 3) A3) :
    (PowerSeries.mk fun n => H.coeff (4 * n)) = A0 ∧
      (PowerSeries.mk fun n => H.coeff (4 * n + 1)) = A1 ∧
      (∀ n : ℕ, H.coeff (4 * n + 2) = 0) ∧
      (PowerSeries.mk fun n => H.coeff (4 * n + 3)) = A3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext n
    rw [PowerSeries.coeff_mk, hH, map_add, map_add, coeff_expand_eq_mod,
      coeff_X_mul_expand_eq_mod _ (by decide), coeff_X_pow_mul_expand _ (by decide : 3 < 4)]
    have hm0 : (4 * n) % 4 = 0 := by omega
    have hm1 : (4 * n) % 4 ≠ 1 := by omega
    have hm3 : (4 * n) % 4 ≠ 3 := by omega
    have hdiv : (4 * n) / 4 = n := by omega
    rw [ite_eq_left hm0, ite_eq_right hm1, ite_eq_right hm3, hdiv, add_zero, add_zero]
  · ext n
    rw [PowerSeries.coeff_mk, hH, map_add, map_add, coeff_expand_eq_mod,
      coeff_X_mul_expand_eq_mod _ (by decide), coeff_X_pow_mul_expand _ (by decide : 3 < 4)]
    have hm0 : (4 * n + 1) % 4 ≠ 0 := by omega
    have hm1 : (4 * n + 1) % 4 = 1 := by omega
    have hm3 : (4 * n + 1) % 4 ≠ 3 := by omega
    have hdiv : (4 * n + 1) / 4 = n := by omega
    rw [ite_eq_right hm0, ite_eq_left hm1, ite_eq_right hm3, hdiv, zero_add, add_zero]
  · intro n
    rw [hH, map_add, map_add, coeff_expand_eq_mod,
      coeff_X_mul_expand_eq_mod _ (by decide), coeff_X_pow_mul_expand _ (by decide : 3 < 4)]
    have hm0 : (4 * n + 2) % 4 ≠ 0 := by omega
    have hm1 : (4 * n + 2) % 4 ≠ 1 := by omega
    have hm3 : (4 * n + 2) % 4 ≠ 3 := by omega
    rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm3, add_zero, add_zero]
  · ext n
    rw [PowerSeries.coeff_mk, hH, map_add, map_add, coeff_expand_eq_mod,
      coeff_X_mul_expand_eq_mod _ (by decide), coeff_X_pow_mul_expand _ (by decide : 3 < 4)]
    have hm0 : (4 * n + 3) % 4 ≠ 0 := by omega
    have hm1 : (4 * n + 3) % 4 ≠ 1 := by omega
    have hm3 : (4 * n + 3) % 4 = 3 := by omega
    have hdiv : (4 * n + 3) / 4 = n := by omega
    rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_left hm3, hdiv, add_zero, zero_add]

/-- 9. Sister 2-adic sequence `OEIS A161803` (defining series and data recorded by Paul D. Hanna;
residue-2 vanishing and `R_0, R_1, R_3` syzygies proved here): existence and single-valuedness
(`∃!`) in `ℤ⟦x⟧`, residue-2 vanishing `a_{161803}(4n + 2) = 0`, residue-3 non-vanishing witness
`a_{161803}(3) = -2`, and polynomial quadrasection syzygies among `R_0, R_1, R_3`. -/
theorem hanna_a161803_quadrasections :
    (∃! A : PowerSeries ℤ, IsHannaA161803Series A) ∧
      (∀ n : ℕ, a161803 (4 * n + 2) = 0) ∧
      a161803 3 = -2 ∧
      R3_161803 * squaresSeries ^ 2 = -(R1_161803 * psiOblSeries ^ 2) ∧
      R1_161803 * (squaresSeries ^ 4 - PowerSeries.X * psiOblSeries ^ 4) =
        2 * R0_161803 * squaresSeries ^ 3 * psiOblSeries ∧
      R3_161803 * (squaresSeries ^ 4 - PowerSeries.X * psiOblSeries ^ 4) =
        -(2 * R0_161803 * squaresSeries * psiOblSeries ^ 3) := by
  obtain ⟨hexists, hquad⟩ :=
    universal_two_adic_quadrasection squaresSeries constantCoeff_squaresSeries
  have hspec : IsHannaA161803Series hannaA161803Series :=
    Classical.epsilon_spec hexists.exists
  obtain ⟨G, ⟨hG0, hHG⟩, _⟩ := hquad hannaA161803Series hspec
  let U : PowerSeries ℤ := PowerSeries.expand 4 (Nat.succ_ne_zero 3) squaresSeries
  let V : PowerSeries ℤ := PowerSeries.expand 4 (Nat.succ_ne_zero 3) psiOblSeries
  have hS3 : squaresSeries ^ 3 = (U + PowerSeries.X * V) ^ 3 :=
    congrArg (· ^ 3) squaresSeries_eq_quadrasection
  have hN_U : PowerSeries.evalNegHom U = U :=
    evalNegHom_expand_even 2 (Nat.succ_ne_zero 1) squaresSeries
  have hN_V : PowerSeries.evalNegHom V = V :=
    evalNegHom_expand_even 2 (Nat.succ_ne_zero 1) psiOblSeries
  have hN_S : PowerSeries.evalNegHom squaresSeries = U - PowerSeries.X * V := by
    have h := congrArg PowerSeries.evalNegHom squaresSeries_eq_quadrasection
    change PowerSeries.evalNegHom squaresSeries =
      PowerSeries.evalNegHom (U + PowerSeries.X * V) at h
    rw [h, map_add, map_mul, hN_U, hN_V, PowerSeries.evalNegHom_X]
    ring
  have hX4 : (PowerSeries.X : PowerSeries ℤ) ^ 4 =
      PowerSeries.expand 4 (Nat.succ_ne_zero 3) PowerSeries.X :=
    (PowerSeries.expand_X 4 (Nat.succ_ne_zero 3)).symm
  have hsplit : hannaA161803Series =
      PowerSeries.expand 4 (Nat.succ_ne_zero 3)
          (G * (squaresSeries ^ 4 - PowerSeries.X * psiOblSeries ^ 4)) +
        PowerSeries.X *
          PowerSeries.expand 4 (Nat.succ_ne_zero 3)
            (G * (2 * squaresSeries ^ 3 * psiOblSeries)) +
        PowerSeries.X ^ 3 *
          PowerSeries.expand 4 (Nat.succ_ne_zero 3)
            (G * (-(2 * squaresSeries * psiOblSeries ^ 3))) := by
    calc
      hannaA161803Series
          = PowerSeries.expand 4 (Nat.succ_ne_zero 3) G *
              ((U + PowerSeries.X * V) ^ 3 * (U - PowerSeries.X * V)) := by
            rw [hHG, hS3, hN_S]
      _ = PowerSeries.expand 4 (Nat.succ_ne_zero 3) G * (U ^ 4 - PowerSeries.X ^ 4 * V ^ 4) +
            PowerSeries.X * (PowerSeries.expand 4 (Nat.succ_ne_zero 3) G * (2 * U ^ 3 * V)) +
            PowerSeries.X ^ 3 *
              (PowerSeries.expand 4 (Nat.succ_ne_zero 3) G * (-(2 * U * V ^ 3))) := by ring
      _ = PowerSeries.expand 4 (Nat.succ_ne_zero 3)
              (G * (squaresSeries ^ 4 - PowerSeries.X * psiOblSeries ^ 4)) +
            PowerSeries.X *
              PowerSeries.expand 4 (Nat.succ_ne_zero 3)
                (G * (2 * squaresSeries ^ 3 * psiOblSeries)) +
            PowerSeries.X ^ 3 *
              PowerSeries.expand 4 (Nat.succ_ne_zero 3)
                (G * (-(2 * squaresSeries * psiOblSeries ^ 3))) := by
            dsimp [U, V]
            rw [hX4]
            simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat]
  obtain ⟨hR0, hR1, hvan2, hR3⟩ := four_section_zero_one_three hsplit
  have hR0' : R0_161803 = G * (squaresSeries ^ 4 - PowerSeries.X * psiOblSeries ^ 4) := hR0
  have hR1' : R1_161803 = G * (2 * squaresSeries ^ 3 * psiOblSeries) := hR1
  have hR3' : R3_161803 = G * (-(2 * squaresSeries * psiOblSeries ^ 3)) := hR3
  have ha3 : a161803 3 = -2 := by
    have hc3 : a161803 3 = R3_161803.coeff 0 := by simp [R3_161803, a161803]
    rw [hc3, hR3', PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [map_ofNat, hG0, constantCoeff_squaresSeries, constantCoeff_psiOblSeries]
  refine ⟨hexists, hvan2, ha3, ?_, ?_, ?_⟩
  · rw [hR3', hR1']; ring
  · rw [hR1', hR0']; ring
  · rw [hR3', hR0']; ring

-- ============================================================================
-- Section 4. 3-Adic Analogue OEIS A161804 Dissection & Trisection Conjectures
-- ============================================================================

theorem hannaA161804Series_eq_expand_mul_psiSeries_cube :
    hannaA161804Series =
      PowerSeries.expand 3 (Nat.succ_ne_zero 2) commonFactorM3Series * psiSeries ^ 3 :=
  hannaA161804Series_eq_expand_mul_of_unitLogDerivCoeff
    constantCoeff_psiSeries unitLogDerivCoeff_psiSeries

/-- 10. 3-adic analogue `OEIS A161804` (defining series recorded by Paul D. Hanna; explicit `M_3`
`ψ`-dissection proved here): `A_{161804}(q)` exists uniquely in `ℤ⟦q⟧` and factors as
`M_3(q^3) * ψ(q)^3` with explicit Euler product for `M_3`. -/
theorem hanna_a161804_exists_unique_and_dissection :
    (∃! A : PowerSeries ℤ, IsHannaA161804Series A) ∧
      ∃! M : PowerSeries ℤ,
        PowerSeries.constantCoeff M = 1 ∧
          HasProd
            (fun k : ℕ =>
              eulerFactor (k + 1)
                ((if (k + 1) % 2 = 1 then (1 : ℤ) else -1) *
                  (4 * ((3 : ℤ) ^ ((k + 1).factorization 3 + 1) - 1))))
            M ∧
          hannaA161804Series = PowerSeries.expand 3 (Nat.succ_ne_zero 2) M * psiSeries ^ 3 :=
  ⟨hanna_a161804_series_exists_unique,
    ⟨commonFactorM3Series,
      ⟨constantCoeff_commonFactorM3Series,
        hasProd_commonFactorM3Series,
        hannaA161804Series_eq_expand_mul_psiSeries_cube⟩,
      fun _ hM => hM.2.1.unique hasProd_commonFactorM3Series⟩⟩

private theorem three_section_three_terms {H B0 B1 B2 : PowerSeries ℤ}
    (hH : H = PowerSeries.expand 3 (Nat.succ_ne_zero 2) B0 +
      PowerSeries.X * PowerSeries.expand 3 (Nat.succ_ne_zero 2) B1 +
      PowerSeries.X ^ 2 * PowerSeries.expand 3 (Nat.succ_ne_zero 2) B2) :
    (PowerSeries.mk fun n => H.coeff (3 * n)) = B0 ∧
      (PowerSeries.mk fun n => H.coeff (3 * n + 1)) = B1 ∧
      (PowerSeries.mk fun n => H.coeff (3 * n + 2)) = B2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    rw [PowerSeries.coeff_mk, hH, map_add, map_add, coeff_expand_eq_mod,
      coeff_X_mul_expand_eq_mod _ (by decide), coeff_X_pow_mul_expand _ (by decide : 2 < 3)]
    have hm0 : (3 * n) % 3 = 0 := by omega
    have hm1 : (3 * n) % 3 ≠ 1 := by omega
    have hm2 : (3 * n) % 3 ≠ 2 := by omega
    have hdiv : (3 * n) / 3 = n := by omega
    rw [ite_eq_left hm0, ite_eq_right hm1, ite_eq_right hm2, hdiv, add_zero, add_zero]
  · ext n
    rw [PowerSeries.coeff_mk, hH, map_add, map_add, coeff_expand_eq_mod,
      coeff_X_mul_expand_eq_mod _ (by decide), coeff_X_pow_mul_expand _ (by decide : 2 < 3)]
    have hm0 : (3 * n + 1) % 3 ≠ 0 := by omega
    have hm1 : (3 * n + 1) % 3 = 1 := by omega
    have hm2 : (3 * n + 1) % 3 ≠ 2 := by omega
    have hdiv : (3 * n + 1) / 3 = n := by omega
    rw [ite_eq_right hm0, ite_eq_left hm1, ite_eq_right hm2, hdiv, zero_add, add_zero]
  · ext n
    rw [PowerSeries.coeff_mk, hH, map_add, map_add, coeff_expand_eq_mod,
      coeff_X_mul_expand_eq_mod _ (by decide), coeff_X_pow_mul_expand _ (by decide : 2 < 3)]
    have hm0 : (3 * n + 2) % 3 ≠ 0 := by omega
    have hm1 : (3 * n + 2) % 3 ≠ 1 := by omega
    have hm2 : (3 * n + 2) % 3 = 2 := by omega
    have hdiv : (3 * n + 2) / 3 = n := by omega
    rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_left hm2, hdiv, add_zero, zero_add]

private theorem expand_three_expand_three (f : PowerSeries ℤ) :
    PowerSeries.expand 3 (Nat.succ_ne_zero 2)
        (PowerSeries.expand 3 (Nat.succ_ne_zero 2) f) =
      PowerSeries.expand 9 (Nat.succ_ne_zero 8) f := by
  ext d
  rw [coeff_expand_eq_mod, coeff_expand_eq_mod, coeff_expand_eq_mod]
  by_cases hd9 : d % 9 = 0
  · have hd3 : d % 3 = 0 := by omega
    have hd3' : (d / 3) % 3 = 0 := by omega
    have hdiv : (d / 3) / 3 = d / 9 := by omega
    rw [ite_eq_left hd3, ite_eq_left hd3', ite_eq_left hd9, hdiv]
  · by_cases hd3 : d % 3 = 0
    · have hd3' : (d / 3) % 3 ≠ 0 := by omega
      rw [ite_eq_left hd3, ite_eq_right hd3', ite_eq_right hd9]
    · rw [ite_eq_right hd3, ite_eq_right hd9]

private theorem ne_zero_of_constantCoeff_eq_one {f : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) : f ≠ 0 := by
  intro h0
  rw [h0, map_zero] at hf
  exact zero_ne_one hf

private theorem evalNegHom_psiSeries_mul_qPochhammerInf_two :
    PowerSeries.evalNegHom psiSeries * qPochhammerInf 2 =
      qPochhammerInf 1 * qPochhammerInf 4 := by
  have h1 : PowerSeries.evalNegHom psiSeries * PowerSeries.evalNegHom (qPochhammerInf 1) =
      qPochhammerInf 2 ^ 2 := by
    have h := congrArg PowerSeries.evalNegHom psiSeries_mul_qPochhammerInf_one
    simpa [map_mul, map_pow, evalNegHom_qPochhammerInf_even (m := 1) (by decide)] using h
  have hne : PowerSeries.evalNegHom (qPochhammerInf 1) ≠ 0 :=
    ((isUnit_qPochhammerInf (by decide)).map PowerSeries.evalNegHom).ne_zero
  apply mul_right_cancel₀ hne
  calc
    PowerSeries.evalNegHom psiSeries * qPochhammerInf 2 *
          PowerSeries.evalNegHom (qPochhammerInf 1)
        = (PowerSeries.evalNegHom psiSeries * PowerSeries.evalNegHom (qPochhammerInf 1)) *
            qPochhammerInf 2 := by ring
    _ = qPochhammerInf 2 ^ 3 := by rw [h1]; ring
    _ = PowerSeries.evalNegHom (qPochhammerInf 1) *
          (qPochhammerInf 1 * qPochhammerInf 4) := evalNegHom_qPochhammerInf_one_mul.symm
    _ = (qPochhammerInf 1 * qPochhammerInf 4) *
          PowerSeries.evalNegHom (qPochhammerInf 1) := by ring

private theorem evalNegHom_expand3_psiSeries_mul_qPochhammerInf_six :
    PowerSeries.evalNegHom (PowerSeries.expand 3 (Nat.succ_ne_zero 2) psiSeries) *
        qPochhammerInf 6 =
      qPochhammerInf 3 * qPochhammerInf 12 := by
  have h := congrArg (PowerSeries.expand 3 (Nat.succ_ne_zero 2))
    evalNegHom_psiSeries_mul_qPochhammerInf_two
  rw [map_mul, map_mul, ← evalNegHom_expand_odd (Nat.succ_ne_zero 2) rfl psiSeries,
    expand_qPochhammerInf (Nat.succ_ne_zero 2) (by decide),
    expand_qPochhammerInf (Nat.succ_ne_zero 2) (by decide),
    expand_qPochhammerInf (Nat.succ_ne_zero 2) (by decide)] at h
  exact h

private theorem evalNegHom_A0Series_mul_qPochhammerInf :
    PowerSeries.evalNegHom A0Series *
        (qPochhammerInf 2 ^ 2 * qPochhammerInf 3 ^ 2 * qPochhammerInf 12 ^ 2) =
      qPochhammerInf 1 * qPochhammerInf 4 * qPochhammerInf 6 ^ 5 := by
  have hA : PowerSeries.evalNegHom A0Series *
      (PowerSeries.evalNegHom (qPochhammerInf 1) * qPochhammerInf 6) =
      qPochhammerInf 2 * PowerSeries.evalNegHom (qPochhammerInf 3) ^ 2 := by
    have h := congrArg PowerSeries.evalNegHom A0Series_mul_qPochhammerInf
    simpa [map_mul, map_pow,
      evalNegHom_qPochhammerInf_even (m := 1) (by decide),
      evalNegHom_qPochhammerInf_even (m := 3) (by decide)] using h
  have hodd3 := evalNegHom_qPochhammerInf_odd_mul (step := 3) (by decide) rfl
  have hne : qPochhammerInf 2 * qPochhammerInf 6 ≠ 0 :=
    mul_ne_zero (qPochhammerInf_ne_zero (by decide)) (qPochhammerInf_ne_zero (by decide))
  apply mul_right_cancel₀ hne
  calc
    PowerSeries.evalNegHom A0Series *
          (qPochhammerInf 2 ^ 2 * qPochhammerInf 3 ^ 2 * qPochhammerInf 12 ^ 2) *
        (qPochhammerInf 2 * qPochhammerInf 6)
        = PowerSeries.evalNegHom A0Series *
            (qPochhammerInf 2 ^ 3) * qPochhammerInf 6 *
            (qPochhammerInf 3 ^ 2 * qPochhammerInf 12 ^ 2) := by ring
    _ = PowerSeries.evalNegHom A0Series *
          (PowerSeries.evalNegHom (qPochhammerInf 1) *
            (qPochhammerInf 1 * qPochhammerInf 4)) * qPochhammerInf 6 *
          (qPochhammerInf 3 ^ 2 * qPochhammerInf 12 ^ 2) := by
          rw [← evalNegHom_qPochhammerInf_one_mul]
    _ = (PowerSeries.evalNegHom A0Series *
          (PowerSeries.evalNegHom (qPochhammerInf 1) * qPochhammerInf 6)) *
          (qPochhammerInf 1 * qPochhammerInf 4) *
          (qPochhammerInf 3 ^ 2 * qPochhammerInf 12 ^ 2) := by ring
    _ = (qPochhammerInf 2 * PowerSeries.evalNegHom (qPochhammerInf 3) ^ 2) *
          (qPochhammerInf 1 * qPochhammerInf 4) *
          (qPochhammerInf 3 ^ 2 * qPochhammerInf 12 ^ 2) := by rw [hA]
    _ = (PowerSeries.evalNegHom (qPochhammerInf 3) *
          (qPochhammerInf 3 * qPochhammerInf 12)) ^ 2 *
          (qPochhammerInf 1 * qPochhammerInf 2 * qPochhammerInf 4) := by ring
    _ = (qPochhammerInf 6 ^ 3) ^ 2 *
          (qPochhammerInf 1 * qPochhammerInf 2 * qPochhammerInf 4) := by rw [hodd3]
    _ = qPochhammerInf 1 * qPochhammerInf 4 * qPochhammerInf 6 ^ 5 *
          (qPochhammerInf 2 * qPochhammerInf 6) := by ring

/-- 11. Proof of the three trisection eta-quotient conjectures recorded by Paul D. Hanna in
`OEIS A161804` (Jul 20, 2009 / Feb 11, 2020; no earlier proof identified in our prior-art
search):
`(i)` `T_1(-q) / T_0(-q) = 3 * A132977(q)`,
`(ii)` `T_2(-q) / T_0(-q) = 3 * A132978(q)`, and
`(iii)` `T_2(q) = T_1(q) * A092848(q)` (`T_2(q) / T_1(q) = A092848(q)` with `T_1(0) = 3 ≠ 0`). -/
theorem hanna_a161804_trisection_conjectures :
    (∀ step : ℕ, 1 ≤ step →
        Multipliable (fun k : ℕ => (1 - PowerSeries.X ^ (step * (k + 1)) : PowerSeries ℤ))) ∧
      IsUnit (PowerSeries.evalNegHom T0_161804) ∧
      PowerSeries.constantCoeff T1_161804 = 3 ∧
      PowerSeries.evalNegHom T1_161804 =
        3 * PowerSeries.evalNegHom T0_161804 * a132977Series ∧
      PowerSeries.evalNegHom T2_161804 =
        3 * PowerSeries.evalNegHom T0_161804 * a132978Series ∧
      T2_161804 = T1_161804 * a092848Series := by
  let P3 : PowerSeries ℤ := PowerSeries.expand 3 (Nat.succ_ne_zero 2) psiSeries
  let U : PowerSeries ℤ := PowerSeries.expand 3 (Nat.succ_ne_zero 2) A0Series
  let V : PowerSeries ℤ := PowerSeries.expand 3 (Nat.succ_ne_zero 2) P3
  have hpsi_tri : psiSeries = U + PowerSeries.X * V := by
    rw [psiSeries_eq_trisection, ← expand_three_expand_three]
  have hpsi_cube : psiSeries ^ 3 = (U + PowerSeries.X * V) ^ 3 := congrArg (· ^ 3) hpsi_tri
  have hX3 : (PowerSeries.X : PowerSeries ℤ) ^ 3 =
      PowerSeries.expand 3 (Nat.succ_ne_zero 2) PowerSeries.X :=
    (PowerSeries.expand_X 3 (Nat.succ_ne_zero 2)).symm
  have hsplit : hannaA161804Series =
      PowerSeries.expand 3 (Nat.succ_ne_zero 2)
          (commonFactorM3Series * (A0Series ^ 3 + PowerSeries.X * P3 ^ 3)) +
        PowerSeries.X *
          PowerSeries.expand 3 (Nat.succ_ne_zero 2)
            (3 * commonFactorM3Series * A0Series ^ 2 * P3) +
        PowerSeries.X ^ 2 *
          PowerSeries.expand 3 (Nat.succ_ne_zero 2)
            (3 * commonFactorM3Series * A0Series * P3 ^ 2) := by
    calc
      hannaA161804Series
          = PowerSeries.expand 3 (Nat.succ_ne_zero 2) commonFactorM3Series *
              (U + PowerSeries.X * V) ^ 3 := by
            rw [hannaA161804Series_eq_expand_mul_psiSeries_cube, hpsi_cube]
      _ = PowerSeries.expand 3 (Nat.succ_ne_zero 2) commonFactorM3Series *
              (U ^ 3 + PowerSeries.X ^ 3 * V ^ 3) +
            PowerSeries.X *
              (PowerSeries.expand 3 (Nat.succ_ne_zero 2) commonFactorM3Series *
                (3 * U ^ 2 * V)) +
            PowerSeries.X ^ 2 *
              (PowerSeries.expand 3 (Nat.succ_ne_zero 2) commonFactorM3Series *
                (3 * U * V ^ 2)) := by ring
      _ = PowerSeries.expand 3 (Nat.succ_ne_zero 2)
              (commonFactorM3Series * (A0Series ^ 3 + PowerSeries.X * P3 ^ 3)) +
            PowerSeries.X *
              PowerSeries.expand 3 (Nat.succ_ne_zero 2)
                (3 * commonFactorM3Series * A0Series ^ 2 * P3) +
            PowerSeries.X ^ 2 *
              PowerSeries.expand 3 (Nat.succ_ne_zero 2)
                (3 * commonFactorM3Series * A0Series * P3 ^ 2) := by
            dsimp [U, V]
            rw [hX3]
            simp only [map_mul, map_add, map_pow, map_ofNat]
            ring
  obtain ⟨hT0_mk, hT1_mk, hT2_mk⟩ := three_section_three_terms hsplit
  have hT0 : T0_161804 = commonFactorM3Series * (A0Series ^ 3 + PowerSeries.X * P3 ^ 3) := hT0_mk
  have hT1 : T1_161804 = 3 * commonFactorM3Series * A0Series ^ 2 * P3 := hT1_mk
  have hT2 : T2_161804 = 3 * commonFactorM3Series * A0Series * P3 ^ 2 := hT2_mk
  have hP3_0 : PowerSeries.constantCoeff P3 = 1 := by
    dsimp [P3]; rw [PowerSeries.constantCoeff_expand, constantCoeff_psiSeries]
  have hUnitT0 : IsUnit (PowerSeries.evalNegHom T0_161804) := by
    refine IsUnit.map PowerSeries.evalNegHom ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, hT0]
    simp [constantCoeff_commonFactorM3Series, constantCoeff_A0Series, hP3_0]
  have hcT1 : PowerSeries.constantCoeff T1_161804 = 3 := by
    rw [hT1]
    simp [map_ofNat, constantCoeff_commonFactorM3Series, constantCoeff_A0Series, hP3_0]
  have hT0_P3 : T0_161804 * P3 = commonFactorM3Series * psiSeries ^ 4 := by
    calc
      T0_161804 * P3 = commonFactorM3Series * ((A0Series ^ 3 + PowerSeries.X * P3 ^ 3) * P3) := by
        rw [hT0]; ring
      _ = commonFactorM3Series * psiSeries ^ 4 := by
        dsimp [P3]; rw [cubic_psi_norm]
  have hN_T0_P3 : PowerSeries.evalNegHom T0_161804 * PowerSeries.evalNegHom P3 =
      PowerSeries.evalNegHom commonFactorM3Series * PowerSeries.evalNegHom psiSeries ^ 4 := by
    simpa [map_mul, map_pow] using congrArg PowerSeries.evalNegHom hT0_P3
  have hq1 := constantCoeff_qPochhammerInf (step := 1) (by decide)
  have hq2 := constantCoeff_qPochhammerInf (step := 2) (by decide)
  have hq3 := constantCoeff_qPochhammerInf (step := 3) (by decide)
  have hq4 := constantCoeff_qPochhammerInf (step := 4) (by decide)
  have hq6 := constantCoeff_qPochhammerInf (step := 6) (by decide)
  have hq12 := constantCoeff_qPochhammerInf (step := 12) (by decide)
  have hNP3_ne : PowerSeries.evalNegHom P3 ≠ 0 := by
    have hUP3 : IsUnit P3 := by rw [PowerSeries.isUnit_iff_constantCoeff, hP3_0]; exact isUnit_one
    exact (hUP3.map PowerSeries.evalNegHom).ne_zero
  have hconj1 : PowerSeries.evalNegHom T1_161804 =
      3 * PowerSeries.evalNegHom T0_161804 * a132977Series := by
    have hU77 : PowerSeries.constantCoeff
        (qPochhammerInf 1 * qPochhammerInf 3 * qPochhammerInf 4 * qPochhammerInf 12) =
        ((1 : ℤˣ) : ℤ) := by simp [hq1, hq3, hq4, hq12]
    have ha77 : a132977Series *
        (qPochhammerInf 1 * qPochhammerInf 3 * qPochhammerInf 4 * qPochhammerInf 12) ^ 2 =
        qPochhammerInf 6 ^ 8 := by
      unfold a132977Series
      rw [mul_assoc, ← mul_pow, PowerSeries.invOfUnit_mul _ 1 hU77, one_pow, mul_one]
    have hcore : PowerSeries.evalNegHom A0Series ^ 2 * PowerSeries.evalNegHom P3 ^ 2 =
        PowerSeries.evalNegHom psiSeries ^ 4 * a132977Series := by
      have hD : qPochhammerInf 2 ^ 4 * qPochhammerInf 3 ^ 4 * qPochhammerInf 6 ^ 2 *
          qPochhammerInf 12 ^ 4 ≠ 0 :=
        ne_zero_of_constantCoeff_eq_one (by simp [hq2, hq3, hq6, hq12])
      apply mul_right_cancel₀ hD
      calc
        PowerSeries.evalNegHom A0Series ^ 2 * PowerSeries.evalNegHom P3 ^ 2 *
              (qPochhammerInf 2 ^ 4 * qPochhammerInf 3 ^ 4 * qPochhammerInf 6 ^ 2 *
                qPochhammerInf 12 ^ 4)
            = (PowerSeries.evalNegHom A0Series *
                (qPochhammerInf 2 ^ 2 * qPochhammerInf 3 ^ 2 * qPochhammerInf 12 ^ 2)) ^ 2 *
              (PowerSeries.evalNegHom P3 * qPochhammerInf 6) ^ 2 := by ring
        _ = (qPochhammerInf 1 * qPochhammerInf 4 * qPochhammerInf 6 ^ 5) ^ 2 *
              (qPochhammerInf 3 * qPochhammerInf 12) ^ 2 := by
              rw [evalNegHom_A0Series_mul_qPochhammerInf]
              dsimp [P3]
              rw [evalNegHom_expand3_psiSeries_mul_qPochhammerInf_six]
        _ = qPochhammerInf 6 ^ 8 *
              (qPochhammerInf 1 ^ 2 * qPochhammerInf 3 ^ 2 * qPochhammerInf 4 ^ 2 *
                qPochhammerInf 6 ^ 2 * qPochhammerInf 12 ^ 2) := by ring
        _ = (a132977Series *
              (qPochhammerInf 1 * qPochhammerInf 3 * qPochhammerInf 4 * qPochhammerInf 12) ^ 2) *
              (qPochhammerInf 1 ^ 2 * qPochhammerInf 3 ^ 2 * qPochhammerInf 4 ^ 2 *
                qPochhammerInf 6 ^ 2 * qPochhammerInf 12 ^ 2) := by rw [← ha77]
        _ = (qPochhammerInf 1 * qPochhammerInf 4) ^ 4 * a132977Series *
              (qPochhammerInf 3 ^ 4 * qPochhammerInf 6 ^ 2 * qPochhammerInf 12 ^ 4) := by ring
        _ = (PowerSeries.evalNegHom psiSeries * qPochhammerInf 2) ^ 4 * a132977Series *
              (qPochhammerInf 3 ^ 4 * qPochhammerInf 6 ^ 2 * qPochhammerInf 12 ^ 4) := by
              rw [← evalNegHom_psiSeries_mul_qPochhammerInf_two]
        _ = PowerSeries.evalNegHom psiSeries ^ 4 * a132977Series *
              (qPochhammerInf 2 ^ 4 * qPochhammerInf 3 ^ 4 * qPochhammerInf 6 ^ 2 *
                qPochhammerInf 12 ^ 4) := by ring
    apply mul_right_cancel₀ hNP3_ne
    have hN_T1 : PowerSeries.evalNegHom T1_161804 =
        3 * PowerSeries.evalNegHom commonFactorM3Series *
          PowerSeries.evalNegHom A0Series ^ 2 * PowerSeries.evalNegHom P3 := by
      simpa [map_mul, map_pow, map_ofNat] using congrArg PowerSeries.evalNegHom hT1
    calc
      PowerSeries.evalNegHom T1_161804 * PowerSeries.evalNegHom P3
          = 3 * PowerSeries.evalNegHom commonFactorM3Series *
              (PowerSeries.evalNegHom A0Series ^ 2 * PowerSeries.evalNegHom P3 ^ 2) := by
            rw [hN_T1]; ring
      _ = 3 * (PowerSeries.evalNegHom commonFactorM3Series *
            PowerSeries.evalNegHom psiSeries ^ 4) * a132977Series := by
            rw [hcore]; ring
      _ = 3 * PowerSeries.evalNegHom T0_161804 * a132977Series * PowerSeries.evalNegHom P3 := by
            rw [← hN_T0_P3]; ring
  have hconj2 : PowerSeries.evalNegHom T2_161804 =
      3 * PowerSeries.evalNegHom T0_161804 * a132978Series := by
    have hU78 : PowerSeries.constantCoeff (qPochhammerInf 1 * qPochhammerInf 4) =
        ((1 : ℤˣ) : ℤ) := by simp [hq1, hq4]
    have ha78 : a132978Series * (qPochhammerInf 1 * qPochhammerInf 4) ^ 3 =
        qPochhammerInf 2 ^ 2 * qPochhammerInf 6 ^ 2 * qPochhammerInf 3 * qPochhammerInf 12 := by
      have hinv78 :
          PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 4) 1 *
              (qPochhammerInf 1 * qPochhammerInf 4) = 1 :=
        PowerSeries.invOfUnit_mul _ 1 hU78
      unfold a132978Series
      calc
        qPochhammerInf 2 ^ 2 * qPochhammerInf 6 ^ 2 * qPochhammerInf 3 * qPochhammerInf 12 *
              (PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 4) 1) ^ 3 *
            (qPochhammerInf 1 * qPochhammerInf 4) ^ 3
            = qPochhammerInf 2 ^ 2 * qPochhammerInf 6 ^ 2 * qPochhammerInf 3 * qPochhammerInf 12 *
                (PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 4) 1 *
                  (qPochhammerInf 1 * qPochhammerInf 4)) ^ 3 := by ring
        _ = qPochhammerInf 2 ^ 2 * qPochhammerInf 6 ^ 2 * qPochhammerInf 3 * qPochhammerInf 12 := by
              rw [hinv78, one_pow, mul_one]
    have hcore : PowerSeries.evalNegHom A0Series * PowerSeries.evalNegHom P3 ^ 3 =
        PowerSeries.evalNegHom psiSeries ^ 4 * a132978Series := by
      have hD : qPochhammerInf 2 ^ 4 * qPochhammerInf 3 ^ 2 * qPochhammerInf 6 ^ 3 *
          qPochhammerInf 12 ^ 2 ≠ 0 :=
        ne_zero_of_constantCoeff_eq_one (by simp [hq2, hq3, hq6, hq12])
      apply mul_right_cancel₀ hD
      calc
        PowerSeries.evalNegHom A0Series * PowerSeries.evalNegHom P3 ^ 3 *
              (qPochhammerInf 2 ^ 4 * qPochhammerInf 3 ^ 2 * qPochhammerInf 6 ^ 3 *
                qPochhammerInf 12 ^ 2)
            = (PowerSeries.evalNegHom A0Series *
                (qPochhammerInf 2 ^ 2 * qPochhammerInf 3 ^ 2 * qPochhammerInf 12 ^ 2)) *
              (PowerSeries.evalNegHom P3 * qPochhammerInf 6) ^ 3 * qPochhammerInf 2 ^ 2 := by ring
        _ = (qPochhammerInf 1 * qPochhammerInf 4 * qPochhammerInf 6 ^ 5) *
              (qPochhammerInf 3 * qPochhammerInf 12) ^ 3 * qPochhammerInf 2 ^ 2 := by
              rw [evalNegHom_A0Series_mul_qPochhammerInf]
              dsimp [P3]
              rw [evalNegHom_expand3_psiSeries_mul_qPochhammerInf_six]
        _ = (qPochhammerInf 2 ^ 2 * qPochhammerInf 6 ^ 2 *
              qPochhammerInf 3 * qPochhammerInf 12) *
              (qPochhammerInf 1 * qPochhammerInf 4 *
                qPochhammerInf 3 ^ 2 * qPochhammerInf 6 ^ 3 * qPochhammerInf 12 ^ 2) := by ring
        _ = (a132978Series * (qPochhammerInf 1 * qPochhammerInf 4) ^ 3) *
              (qPochhammerInf 1 * qPochhammerInf 4 *
                qPochhammerInf 3 ^ 2 * qPochhammerInf 6 ^ 3 * qPochhammerInf 12 ^ 2) := by
              rw [← ha78]
        _ = (qPochhammerInf 1 * qPochhammerInf 4) ^ 4 * a132978Series *
              (qPochhammerInf 3 ^ 2 * qPochhammerInf 6 ^ 3 * qPochhammerInf 12 ^ 2) := by ring
        _ = (PowerSeries.evalNegHom psiSeries * qPochhammerInf 2) ^ 4 * a132978Series *
              (qPochhammerInf 3 ^ 2 * qPochhammerInf 6 ^ 3 * qPochhammerInf 12 ^ 2) := by
              rw [← evalNegHom_psiSeries_mul_qPochhammerInf_two]
        _ = PowerSeries.evalNegHom psiSeries ^ 4 * a132978Series *
              (qPochhammerInf 2 ^ 4 * qPochhammerInf 3 ^ 2 * qPochhammerInf 6 ^ 3 *
                qPochhammerInf 12 ^ 2) := by ring
    apply mul_right_cancel₀ hNP3_ne
    have hN_T2 : PowerSeries.evalNegHom T2_161804 =
        3 * PowerSeries.evalNegHom commonFactorM3Series *
          PowerSeries.evalNegHom A0Series * PowerSeries.evalNegHom P3 ^ 2 := by
      simpa [map_mul, map_pow, map_ofNat] using congrArg PowerSeries.evalNegHom hT2
    calc
      PowerSeries.evalNegHom T2_161804 * PowerSeries.evalNegHom P3
          = 3 * PowerSeries.evalNegHom commonFactorM3Series *
              (PowerSeries.evalNegHom A0Series * PowerSeries.evalNegHom P3 ^ 3) := by
            rw [hN_T2]; ring
      _ = 3 * (PowerSeries.evalNegHom commonFactorM3Series *
            PowerSeries.evalNegHom psiSeries ^ 4) * a132978Series := by
            rw [hcore]; ring
      _ = 3 * PowerSeries.evalNegHom T0_161804 * a132978Series * PowerSeries.evalNegHom P3 := by
            rw [← hN_T0_P3]; ring
  have hconj3 : T2_161804 = T1_161804 * a092848Series := by
    have hU48 : PowerSeries.constantCoeff (qPochhammerInf 2 * qPochhammerInf 3 ^ 3) =
        ((1 : ℤˣ) : ℤ) := by simp [hq2, hq3]
    have ha48 : a092848Series * (qPochhammerInf 2 * qPochhammerInf 3 ^ 3) =
        qPochhammerInf 1 * qPochhammerInf 6 ^ 3 := by
      unfold a092848Series
      rw [mul_assoc, PowerSeries.invOfUnit_mul _ 1 hU48, mul_one]
    have hP3_q : P3 * qPochhammerInf 3 = qPochhammerInf 6 ^ 2 := by
      have h := congrArg (PowerSeries.expand 3 (Nat.succ_ne_zero 2))
        psiSeries_mul_qPochhammerInf_one
      rw [map_mul, map_pow, expand_qPochhammerInf (Nat.succ_ne_zero 2) (by decide),
        expand_qPochhammerInf (Nat.succ_ne_zero 2) (by decide)] at h
      exact h
    have hratio : P3 = A0Series * a092848Series := by
      have hD : qPochhammerInf 1 * qPochhammerInf 2 * qPochhammerInf 3 ^ 3 * qPochhammerInf 6 ≠
          0 := ne_zero_of_constantCoeff_eq_one (by simp [hq1, hq2, hq3, hq6])
      apply mul_right_cancel₀ hD
      calc
        P3 * (qPochhammerInf 1 * qPochhammerInf 2 * qPochhammerInf 3 ^ 3 * qPochhammerInf 6)
            = (P3 * qPochhammerInf 3) *
                (qPochhammerInf 1 * qPochhammerInf 2 * qPochhammerInf 3 ^ 2 * qPochhammerInf 6) := by
              ring
        _ = qPochhammerInf 6 ^ 2 *
              (qPochhammerInf 1 * qPochhammerInf 2 * qPochhammerInf 3 ^ 2 * qPochhammerInf 6) := by
              rw [hP3_q]
        _ = (qPochhammerInf 2 * qPochhammerInf 3 ^ 2) *
              (qPochhammerInf 1 * qPochhammerInf 6 ^ 3) := by ring
        _ = (A0Series * (qPochhammerInf 1 * qPochhammerInf 6)) *
              (a092848Series * (qPochhammerInf 2 * qPochhammerInf 3 ^ 3)) := by
              rw [← A0Series_mul_qPochhammerInf, ← ha48]
        _ = A0Series * a092848Series *
              (qPochhammerInf 1 * qPochhammerInf 2 * qPochhammerInf 3 ^ 3 * qPochhammerInf 6) := by
              ring
    rw [hT2, hT1, pow_two P3, hratio]
    ring
  exact ⟨fun _ hs => multipliable_qPochhammerInf hs, hUnitT0, hcT1, hconj1, hconj2, hconj3⟩

end OeisA161800
