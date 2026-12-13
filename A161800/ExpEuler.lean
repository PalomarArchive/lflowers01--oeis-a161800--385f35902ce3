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
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Tactic.Ring

/-!
# Rational Exponential Bridge, Master `K`-Section Equivalence & Universal `p`-Adic Euler Products

This module develops the formal power-series differential and Euler-product machinery for
Paul D. Hanna's `p`-adic divisor-exponential cluster (`OEIS A161800`–`A161804`):

1. **Rational `exp` / `subst` & `eulerTheta` ODE Bridge:** Connects `HasSum (ratExpTerm ...)` in
   `ℚ⟦q⟧` to `(PowerSeries.exp ℚ).subst (ratLogSeries c)` and characterizes it uniquely by
   `constantCoeff E = 1` and `eulerTheta E = (∑_{n ≥ 1} c(n) q^n) * E`.
2. **Master `K`-Section `eulerTheta` Divisibility Equivalence:** Over `[CommRing R] [HasUniqueDiv R]`,
   characterizes `A = PowerSeries.expand K hK F * B` (`constantCoeff = 1`) by equality of
   `unitLogDerivCoeffR A n` and `unitLogDerivCoeffR B n` for all `n ≥ 1` with `¬ (K ∣ n)` (used
   for the two universal laws below and for sufficiency in `hanna_parametric_2adic_iff`).
3. **Unit Euler-Exponent Extraction & Universal `p`-Adic Laws:** Extracts unique integer Euler
   exponents `b : ℕ → ℤ` for any `f ∈ 1 + qℤ⟦q⟧`, proves `IsIntExpOfLogCoeffs` for `f`, and
   establishes `universal_p_adic_hanna_transform` (`H_p[f](q) = M(q^p) * f(q)^p`) and
   `universal_two_adic_quadrasection` (`H_2[f](q) = G(q^4) * f(q)^3 * f(-q)`).
4. **2-Adic & 3-Adic `a002129` Arithmetic, Explicit Euler Products & Parametric Integrality:**
   Proves the 2-adic and 3-adic divisor evaluations of `a002129`, the explicit `HasProd` Euler
   products for `hannaSeries`, `F` (`commonFactorFExp`), and `M_3` (`commonFactorM3Exp`),
   `hanna_series_exists_unique`, and `hanna_parametric_2adic_integrality_iff`.

*Classical big-Witt and Dold-congruence context:* Mathematically, the weight `p^(v_p(n) + 1)` is
the logarithmic-derivative ghost sequence of `(1 - q)^(-p) ∏_{j ≥ 1} (1 - q^(p^j))^(-(p - 1))`, so
universal `p`-adic integrality of `exp(∑_{n ≥ 1} c_f(n) p^(v_p(n) + 1) q^n / n)` is an instance of
ghost-map multiplicativity for big Witt vectors (see L. Hesselholt, "The big de Rham–Witt complex,"
*Acta Math.* 214 (2015), 135–207), and Theorem 8's dyadic divisibility criterion
`2^a ∣ ((3 - 2^(a + 1)) c(a) - (3 - 2^a) c(a - 1))` specializes the classical Gauss–Dold–Fermat
congruences characterizing integer-coefficient formal exponentials (see J. Byszewski, M. Graff, and
T. Ward, "Dold sequences, periodic points, and dynamics," *Bull. Lond. Math. Soc.* 53 (2021),
1263–1298). This formalization contributes the explicit `p`-section and `4`-section product
factorizations (`M(q^p) * f(q)^p`, `G(q^4) * f(q)^3 * f(-q)`), the explicit `F` and `M_3` Euler
products, and complete Lean 4 proofs in `PowerSeries ℤ` / `PowerSeries ℚ` resolving the five
conjectures recorded by Hanna (`2` in `OEIS A161800` and `3` in `OEIS A161804`, with no earlier
proof identified in our prior-art search).
-/

@[expose] public section

namespace OeisA161800

open scoped PowerSeries.WithPiTopology

-- ============================================================================
-- Section 1. Rational `exp` / `subst` & `eulerTheta` ODE Bridge
-- ============================================================================

@[simp]
theorem constantCoeff_ratLogSeries (c : ℕ → ℚ) :
    PowerSeries.constantCoeff (ratLogSeries c) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ratLogSeries, PowerSeries.coeff_mk,
    ite_eq_left rfl]

theorem hasSubst_ratLogSeries (c : ℕ → ℚ) : PowerSeries.HasSubst (ratLogSeries c) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_ratLogSeries c)

theorem ratLogSeries_congr {c₁ c₂ : ℕ → ℚ} (h : ∀ n ≥ 1, c₁ n = c₂ n) :
    ratLogSeries c₁ = ratLogSeries c₂ := by
  ext n
  rw [ratLogSeries, ratLogSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with hn
  · rfl
  · rw [h n (Nat.pos_of_ne_zero hn)]

theorem coeff_ratExpTerm_eq_zero_of_lt {L : PowerSeries ℚ}
    (hL : PowerSeries.constantCoeff L = 0) {d m : ℕ} (hdm : d < m) :
    (ratExpTerm L m).coeff d = 0 := by
  rw [ratExpTerm, PowerSeries.coeff_C_mul]
  have hord : (d : ℕ∞) < (L ^ m).order :=
    lt_of_lt_of_le (by exact_mod_cast hdm) (PowerSeries.le_order_pow_of_constantCoeff_eq_zero m hL)
  rw [PowerSeries.coeff_of_lt_order d hord, mul_zero]

theorem coeff_exp_subst_eq_sum {L : PowerSeries ℚ}
    (hL : PowerSeries.constantCoeff L = 0) (d : ℕ) :
    PowerSeries.coeff d ((PowerSeries.exp ℚ).subst L) =
      ∑ m ∈ Finset.range (d + 1), (ratExpTerm L m).coeff d := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hL)
    (PowerSeries.exp ℚ) d]
  have hterm : ∀ m : ℕ,
      PowerSeries.coeff m (PowerSeries.exp ℚ) • PowerSeries.coeff d (L ^ m) =
        (ratExpTerm L m).coeff d := by
    intro m
    rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div, smul_eq_mul,
      ratExpTerm, PowerSeries.coeff_C_mul]
  rw [finsum_congr hterm]
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range (d + 1)) ?_
  intro m hm
  rw [Function.mem_support] at hm
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hle
  exact hm (coeff_ratExpTerm_eq_zero_of_lt hL (by omega))

theorem hasSum_ratExpTerm_of_constantCoeff_zero {L : PowerSeries ℚ}
    (hL : PowerSeries.constantCoeff L = 0) :
    HasSum (ratExpTerm L) ((PowerSeries.exp ℚ).subst L) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ]
  intro d
  rw [coeff_exp_subst_eq_sum hL d]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  rw [Finset.mem_range] at hm
  exact coeff_ratExpTerm_eq_zero_of_lt hL (by omega)

theorem hasSum_ratExpTerm_iff_of_constantCoeff_zero {L : PowerSeries ℚ}
    (hL : PowerSeries.constantCoeff L = 0) (E : PowerSeries ℚ) :
    HasSum (ratExpTerm L) E ↔ E = (PowerSeries.exp ℚ).subst L :=
  ⟨fun h => h.unique (hasSum_ratExpTerm_of_constantCoeff_zero hL),
    fun h => h ▸ hasSum_ratExpTerm_of_constantCoeff_zero hL⟩

theorem hasSum_ratExpTerm_ratLogSeries_iff (c : ℕ → ℚ) (E : PowerSeries ℚ) :
    HasSum (ratExpTerm (ratLogSeries c)) E ↔ E = (PowerSeries.exp ℚ).subst (ratLogSeries c) :=
  hasSum_ratExpTerm_iff_of_constantCoeff_zero (constantCoeff_ratLogSeries c) E

theorem existsUnique_hasSum_ratExpTerm (c : ℕ → ℚ) :
    ∃! E : PowerSeries ℚ, HasSum (ratExpTerm (ratLogSeries c)) E :=
  ⟨(PowerSeries.exp ℚ).subst (ratLogSeries c),
    (hasSum_ratExpTerm_ratLogSeries_iff c _).mpr rfl,
    fun _ hE => (hasSum_ratExpTerm_ratLogSeries_iff c _).mp hE⟩

@[simp]
theorem constantCoeff_exp_subst_ratLogSeries (c : ℕ → ℚ) :
    PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst (ratLogSeries c) : PowerSeries ℚ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_exp_subst_eq_sum (constantCoeff_ratLogSeries c) 0, Finset.range_one,
    Finset.sum_singleton, ratExpTerm, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, map_one, PowerSeries.coeff_one, ite_eq_left rfl]

theorem constantCoeff_of_hasSum_ratExpTerm {c : ℕ → ℚ} {E : PowerSeries ℚ}
    (hE : HasSum (ratExpTerm (ratLogSeries c)) E) :
    PowerSeries.constantCoeff E = 1 := by
  rw [(hasSum_ratExpTerm_ratLogSeries_iff c E).mp hE, constantCoeff_exp_subst_ratLogSeries]

@[simp]
theorem coeff_eulerTheta {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    (eulerTheta f).coeff n = (n : R) * f.coeff n := by
  rw [eulerTheta, ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero =>
    simp
  | succ n =>
    rw [ite_eq_left (Nat.le_add_left 1 n), Nat.add_sub_cancel, PowerSeries.coeff_derivative,
      Nat.cast_add, Nat.cast_one, mul_comm]

@[simp]
theorem constantCoeff_eulerTheta {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    PowerSeries.constantCoeff (eulerTheta f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eulerTheta, Nat.cast_zero, zero_mul]

theorem eulerTheta_mul {R : Type*} [CommSemiring R] (f g : PowerSeries R) :
    eulerTheta (f * g) = f * eulerTheta g + g * eulerTheta f := by
  simp only [eulerTheta, PowerSeries.derivative.leibniz, smul_eq_mul]
  ring

@[simp]
theorem eulerTheta_one {R : Type*} [CommSemiring R] : eulerTheta (1 : PowerSeries R) = 0 := by
  rw [eulerTheta, PowerSeries.derivative_one, mul_zero]

theorem map_eulerTheta {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (eulerTheta f) = eulerTheta (PowerSeries.map φ f) := by
  ext n
  simp [coeff_eulerTheta]

theorem eulerTheta_ratLogSeries (c : ℕ → ℚ) :
    eulerTheta (ratLogSeries c) = PowerSeries.mk fun n => if n = 0 then 0 else c n := by
  ext n
  rw [coeff_eulerTheta, ratLogSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with hn
  · simp [hn]
  · have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [mul_comm, div_mul_cancel₀ _ hnQ]

theorem eq_of_eulerTheta_eq_mul {R : Type*} [CommRing R] [HasUniqueDiv R]
    {C_seq E₁ E₂ : PowerSeries R} (hC0 : PowerSeries.constantCoeff C_seq = 0)
    (h1 : PowerSeries.constantCoeff E₁ = 1) (h2 : PowerSeries.constantCoeff E₂ = 1)
    (hODE1 : eulerTheta E₁ = C_seq * E₁) (hODE2 : eulerTheta E₂ = C_seq * E₂) :
    E₁ = E₂ := by
  let D : PowerSeries R := PowerSeries.mk fun p => C_seq.coeff (p + 1)
  have hCD : C_seq = PowerSeries.X * D := by
    simpa [D, hC0] using PowerSeries.sub_const_eq_X_mul_shift C_seq
  have hD1 : PowerSeries.derivative E₁ = D * E₁ := by
    apply PowerSeries.X_pow_mul_cancel (k := 1)
    simpa [pow_one, eulerTheta, hCD, mul_assoc] using hODE1
  have hD2 : PowerSeries.derivative E₂ = D * E₂ := by
    apply PowerSeries.X_pow_mul_cancel (k := 1)
    simpa [pow_one, eulerTheta, hCD, mul_assoc] using hODE2
  let u₂ : (PowerSeries R)ˣ :=
    { val := E₂
      inv := PowerSeries.invOfUnit E₂ 1
      val_inv := PowerSeries.mul_invOfUnit E₂ 1 (by simpa using h2)
      inv_val := PowerSeries.invOfUnit_mul E₂ 1 (by simpa using h2) }
  have hval_inv : E₂ * (↑u₂⁻¹ : PowerSeries R) = 1 := u₂.mul_inv
  have hinv_val : (↑u₂⁻¹ : PowerSeries R) * E₂ = 1 := u₂.inv_mul
  have hprod : E₁ * (↑u₂⁻¹ : PowerSeries R) = 1 := by
    apply PowerSeries.derivative.ext
    · rw [PowerSeries.derivative.leibniz, PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul,
        PowerSeries.derivative_inv u₂]
      change E₁ * (-(↑u₂⁻¹ : PowerSeries R) ^ 2 * PowerSeries.derivative E₂) +
        (↑u₂⁻¹ : PowerSeries R) * PowerSeries.derivative E₁ = 0
      rw [hD1, hD2]
      calc
        E₁ * (-(↑u₂⁻¹ : PowerSeries R) ^ 2 * (D * E₂)) +
            (↑u₂⁻¹ : PowerSeries R) * (D * E₁)
          = D * E₁ * (↑u₂⁻¹ : PowerSeries R) * (1 - E₂ * (↑u₂⁻¹ : PowerSeries R)) := by ring
        _ = 0 := by rw [hval_inv, sub_self, mul_zero]
    · change PowerSeries.constantCoeff (E₁ * PowerSeries.invOfUnit E₂ 1) =
        PowerSeries.constantCoeff (1 : PowerSeries R)
      simp [h1]
  calc
    E₁ = E₁ * ((↑u₂⁻¹ : PowerSeries R) * E₂) := by rw [hinv_val, mul_one]
    _ = (E₁ * (↑u₂⁻¹ : PowerSeries R)) * E₂ := (mul_assoc _ _ _).symm
    _ = E₂ := by rw [hprod, one_mul]

theorem eq_exp_subst_ratLogSeries_iff (c : ℕ → ℚ) (E : PowerSeries ℚ) :
    E = (PowerSeries.exp ℚ).subst (ratLogSeries c) ↔
      PowerSeries.constantCoeff E = 1 ∧
        eulerTheta E = (PowerSeries.mk fun n => if n = 0 then 0 else c n) * E := by
  constructor
  · rintro rfl
    refine ⟨constantCoeff_exp_subst_ratLogSeries c, ?_⟩
    rw [eulerTheta, PowerSeries.derivative_subst (hasSubst_ratLogSeries c),
      PowerSeries.derivative_exp ℚ, ← eulerTheta_ratLogSeries c, eulerTheta]
    ring
  · rintro ⟨hE0, hODE⟩
    let E₀ : PowerSeries ℚ := (PowerSeries.exp ℚ).subst (ratLogSeries c)
    have hE₀_ode : eulerTheta E₀ = (PowerSeries.mk fun n => if n = 0 then 0 else c n) * E₀ := by
      dsimp [E₀]
      rw [eulerTheta, PowerSeries.derivative_subst (hasSubst_ratLogSeries c),
        PowerSeries.derivative_exp ℚ, ← eulerTheta_ratLogSeries c, eulerTheta]
      ring
    have hC0 : PowerSeries.constantCoeff (PowerSeries.mk fun n => if n = 0 then 0 else c n) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, ite_eq_left rfl]
    exact eq_of_eulerTheta_eq_mul hC0 hE0 (constantCoeff_exp_subst_ratLogSeries c) hODE hE₀_ode

theorem hasSum_ratExpTerm_ratLogSeries_iff_ode (c : ℕ → ℚ) (E : PowerSeries ℚ) :
    HasSum (ratExpTerm (ratLogSeries c)) E ↔
      PowerSeries.constantCoeff E = 1 ∧
        eulerTheta E = (PowerSeries.mk fun n => if n = 0 then 0 else c n) * E :=
  (hasSum_ratExpTerm_ratLogSeries_iff c E).trans (eq_exp_subst_ratLogSeries_iff c E)

theorem toRatPowerSeries_injective : Function.Injective toRatPowerSeries :=
  PowerSeries.map_injective _ Int.cast_injective

theorem existsUnique_of_isIntExpOfLogCoeffs {c : ℕ → ℚ} {A : PowerSeries ℤ}
    (hA : IsIntExpOfLogCoeffs c A) : ∃! B : PowerSeries ℤ, IsIntExpOfLogCoeffs c B :=
  ⟨A, hA, fun _ hB => toRatPowerSeries_injective (hB.unique hA)⟩

-- ============================================================================
-- Section 2. `unitLogDerivCoeffR` & Master `K`-Section Divisibility Equivalence
-- ============================================================================

/-- Formal logarithmic-derivative series `(q f'(q)) * f(q)⁻¹` over any commutative ring `R`.
Intended for unit series with `constantCoeff f = 1`. -/
noncomputable def logDerivSeries {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  eulerTheta f * PowerSeries.invOfUnit f 1

/-- Formal logarithmic-derivative coefficient `[q^n] ((q f'(q)) * f(q)⁻¹)` over `R`. -/
noncomputable def unitLogDerivCoeffR {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) : R :=
  (logDerivSeries f).coeff n

@[simp]
theorem unitLogDerivCoeffR_int (f : PowerSeries ℤ) (n : ℕ) :
    unitLogDerivCoeffR f n = unitLogDerivCoeff f n :=
  rfl

@[simp]
theorem constantCoeff_logDerivSeries {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries.constantCoeff (logDerivSeries f) = 0 := by
  simp [logDerivSeries]

@[simp]
theorem unitLogDerivCoeffR_zero {R : Type*} [CommRing R] (f : PowerSeries R) :
    unitLogDerivCoeffR f 0 = 0 := by
  rw [unitLogDerivCoeffR, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logDerivSeries]

theorem logDerivSeries_mul_self {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) :
    logDerivSeries f * f = eulerTheta f := by
  rw [logDerivSeries, mul_assoc, PowerSeries.invOfUnit_mul f 1 (by simpa using hf), mul_one]

theorem logDerivSeries_mul {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    logDerivSeries (f * g) = logDerivSeries f + logDerivSeries g := by
  have hfg : PowerSeries.constantCoeff (f * g) = 1 := by simp [hf, hg]
  calc
    logDerivSeries (f * g)
      = eulerTheta (f * g) * PowerSeries.invOfUnit (f * g) 1 := rfl
    _ = (f * (logDerivSeries g * g) + g * (logDerivSeries f * f)) *
          PowerSeries.invOfUnit (f * g) 1 := by
        rw [eulerTheta_mul, logDerivSeries_mul_self hf, logDerivSeries_mul_self hg]
    _ = (logDerivSeries f + logDerivSeries g) *
          ((f * g) * PowerSeries.invOfUnit (f * g) 1) := by
        ring
    _ = logDerivSeries f + logDerivSeries g := by
        rw [PowerSeries.mul_invOfUnit (f * g) 1 (by simpa using hfg), mul_one]

theorem unitLogDerivCoeffR_mul {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) (n : ℕ) :
    unitLogDerivCoeffR (f * g) n = unitLogDerivCoeffR f n + unitLogDerivCoeffR g n := by
  rw [unitLogDerivCoeffR, logDerivSeries_mul hf hg, map_add]
  rfl

@[simp]
theorem logDerivSeries_one {R : Type*} [CommRing R] :
    logDerivSeries (1 : PowerSeries R) = 0 := by
  simp [logDerivSeries]

@[simp]
theorem unitLogDerivCoeffR_one {R : Type*} [CommRing R] (n : ℕ) :
    unitLogDerivCoeffR (1 : PowerSeries R) n = 0 := by
  simp [unitLogDerivCoeffR]

theorem logDerivSeries_pow {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (m : ℕ) :
    logDerivSeries (f ^ m) = m • logDerivSeries f := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfm : PowerSeries.constantCoeff (f ^ m) = 1 := by simp [hf]
    rw [pow_succ, logDerivSeries_mul hfm hf, ih, succ_nsmul]

theorem unitLogDerivCoeffR_pow {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (m n : ℕ) :
    unitLogDerivCoeffR (f ^ m) n = (m : R) * unitLogDerivCoeffR f n := by
  rw [unitLogDerivCoeffR, logDerivSeries_pow hf m, map_nsmul, nsmul_eq_mul]
  rfl

theorem logDerivSeries_invOfUnit {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) :
    logDerivSeries (PowerSeries.invOfUnit f 1) = -logDerivSeries f := by
  have hinv : PowerSeries.constantCoeff (PowerSeries.invOfUnit f 1) = 1 := by simp
  have hsum : logDerivSeries f + logDerivSeries (PowerSeries.invOfUnit f 1) = 0 := by
    rw [← logDerivSeries_mul hf hinv,
      PowerSeries.mul_invOfUnit f 1 (by simpa using hf), logDerivSeries_one]
  exact eq_neg_of_add_eq_zero_right hsum

theorem unitLogDerivCoeffR_invOfUnit {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (n : ℕ) :
    unitLogDerivCoeffR (PowerSeries.invOfUnit f 1) n = -unitLogDerivCoeffR f n := by
  rw [unitLogDerivCoeffR, logDerivSeries_invOfUnit hf, map_neg]
  rfl

@[simp]
theorem constantCoeff_rescale_apply {R : Type*} [CommSemiring R] (r : R) (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.rescale r f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem eulerTheta_rescale {R : Type*} [CommSemiring R] (r : R) (f : PowerSeries R) :
    eulerTheta (PowerSeries.rescale r f) = PowerSeries.rescale r (eulerTheta f) := by
  ext n
  simp only [coeff_eulerTheta, PowerSeries.coeff_rescale]
  ring

theorem logDerivSeries_rescale {R : Type*} [CommRing R] (r : R) {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) :
    logDerivSeries (PowerSeries.rescale r f) = PowerSeries.rescale r (logDerivSeries f) := by
  have hrf : PowerSeries.constantCoeff (PowerSeries.rescale r f) = 1 := by
    rw [constantCoeff_rescale_apply, hf]
  have hinv : PowerSeries.invOfUnit (PowerSeries.rescale r f) 1 =
      PowerSeries.rescale r (PowerSeries.invOfUnit f 1) := by
    calc
      PowerSeries.invOfUnit (PowerSeries.rescale r f) 1
        = PowerSeries.invOfUnit (PowerSeries.rescale r f) 1 *
            PowerSeries.rescale r (f * PowerSeries.invOfUnit f 1) := by
          rw [PowerSeries.mul_invOfUnit f 1 (by simpa using hf), map_one, mul_one]
      _ = (PowerSeries.invOfUnit (PowerSeries.rescale r f) 1 * PowerSeries.rescale r f) *
            PowerSeries.rescale r (PowerSeries.invOfUnit f 1) := by
          rw [map_mul, mul_assoc]
      _ = PowerSeries.rescale r (PowerSeries.invOfUnit f 1) := by
          rw [PowerSeries.invOfUnit_mul _ 1 (by simpa using hrf), one_mul]
  rw [logDerivSeries, eulerTheta_rescale, hinv, ← map_mul]
  rfl

theorem unitLogDerivCoeffR_rescale {R : Type*} [CommRing R] (r : R) {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (n : ℕ) :
    unitLogDerivCoeffR (PowerSeries.rescale r f) n = r ^ n * unitLogDerivCoeffR f n := by
  rw [unitLogDerivCoeffR, logDerivSeries_rescale r hf, PowerSeries.coeff_rescale]
  rfl

theorem unitLogDerivCoeffR_evalNegHom {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (n : ℕ) :
    unitLogDerivCoeffR (PowerSeries.evalNegHom f) n = (-1 : R) ^ n * unitLogDerivCoeffR f n :=
  unitLogDerivCoeffR_rescale (-1 : R) hf n

theorem map_logDerivSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map φ (logDerivSeries f) = logDerivSeries (PowerSeries.map φ f) := by
  have hφf : PowerSeries.constantCoeff (PowerSeries.map φ f) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_one]
  have hinv : PowerSeries.map φ (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ f) 1 := by
    calc
      PowerSeries.map φ (PowerSeries.invOfUnit f 1)
        = PowerSeries.map φ (PowerSeries.invOfUnit f 1) *
            (PowerSeries.map φ f * PowerSeries.invOfUnit (PowerSeries.map φ f) 1) := by
          rw [PowerSeries.mul_invOfUnit _ 1 (by simpa using hφf), mul_one]
      _ = PowerSeries.map φ (PowerSeries.invOfUnit f 1 * f) *
            PowerSeries.invOfUnit (PowerSeries.map φ f) 1 := by
          rw [← mul_assoc, ← map_mul]
      _ = PowerSeries.invOfUnit (PowerSeries.map φ f) 1 := by
          rw [PowerSeries.invOfUnit_mul f 1 (by simpa using hf), map_one, one_mul]
  rw [logDerivSeries, map_mul, map_eulerTheta, hinv]
  rfl

theorem map_unitLogDerivCoeffR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 1) (n : ℕ) :
    φ (unitLogDerivCoeffR f n) = unitLogDerivCoeffR (PowerSeries.map φ f) n := by
  rw [unitLogDerivCoeffR, ← PowerSeries.coeff_map, map_logDerivSeries φ hf]
  rfl

theorem eulerTheta_expand {R : Type*} [CommRing R] {K : ℕ} (hK : K ≠ 0) (F : PowerSeries R) :
    eulerTheta (PowerSeries.expand K hK F) = (K : R) • PowerSeries.expand K hK (eulerTheta F) := by
  ext n
  rw [coeff_eulerTheta, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_expand K hK,
    PowerSeries.coeff_expand K hK]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hK), coeff_eulerTheta, Nat.cast_mul,
      mul_assoc]
  · simp

theorem logDerivSeries_expand {R : Type*} [CommRing R] {K : ℕ} (hK : K ≠ 0) {F : PowerSeries R}
    (hF : PowerSeries.constantCoeff F = 1) :
    logDerivSeries (PowerSeries.expand K hK F) =
      (K : R) • PowerSeries.expand K hK (logDerivSeries F) := by
  have hKF : PowerSeries.constantCoeff (PowerSeries.expand K hK F) = 1 := by
    rw [PowerSeries.constantCoeff_expand, hF]
  have hinv : PowerSeries.invOfUnit (PowerSeries.expand K hK F) 1 =
      PowerSeries.expand K hK (PowerSeries.invOfUnit F 1) := by
    calc
      PowerSeries.invOfUnit (PowerSeries.expand K hK F) 1
        = PowerSeries.invOfUnit (PowerSeries.expand K hK F) 1 *
            PowerSeries.expand K hK (F * PowerSeries.invOfUnit F 1) := by
          rw [PowerSeries.mul_invOfUnit F 1 (by simpa using hF), map_one, mul_one]
      _ = (PowerSeries.invOfUnit (PowerSeries.expand K hK F) 1 *
            PowerSeries.expand K hK F) *
            PowerSeries.expand K hK (PowerSeries.invOfUnit F 1) := by
          rw [map_mul, mul_assoc]
      _ = PowerSeries.expand K hK (PowerSeries.invOfUnit F 1) := by
          rw [PowerSeries.invOfUnit_mul _ 1 (by simpa using hKF), one_mul]
  rw [logDerivSeries, eulerTheta_expand hK F, hinv, smul_mul_assoc, ← map_mul]
  rfl

theorem unitLogDerivCoeffR_expand_of_not_dvd {R : Type*} [CommRing R] {K : ℕ} (hK : K ≠ 0)
    {F : PowerSeries R} (hF : PowerSeries.constantCoeff F = 1) {n : ℕ} (hn : ¬ K ∣ n) :
    unitLogDerivCoeffR (PowerSeries.expand K hK F) n = 0 := by
  rw [unitLogDerivCoeffR, logDerivSeries_expand hK hF, PowerSeries.coeff_smul,
    PowerSeries.coeff_expand_of_not_dvd K hK _ hn, smul_zero]

theorem unitLogDerivCoeffR_expand_mul {R : Type*} [CommRing R] {K : ℕ} (hK : K ≠ 0)
    {F : PowerSeries R} (hF : PowerSeries.constantCoeff F = 1) (m : ℕ) :
    unitLogDerivCoeffR (PowerSeries.expand K hK F) (K * m) =
      (K : R) * unitLogDerivCoeffR F m := by
  rw [unitLogDerivCoeffR, logDerivSeries_expand hK hF, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_expand_mul K hK]
  rfl

theorem unitLogDerivCoeffR_exp_subst_ratLogSeries (c : ℕ → ℚ) (n : ℕ) :
    unitLogDerivCoeffR ((PowerSeries.exp ℚ).subst (ratLogSeries c) : PowerSeries ℚ) n =
      if n = 0 then 0 else c n := by
  let E : PowerSeries ℚ := (PowerSeries.exp ℚ).subst (ratLogSeries c)
  have hE0 : PowerSeries.constantCoeff E = 1 := constantCoeff_exp_subst_ratLogSeries c
  have hODE : eulerTheta E = (PowerSeries.mk fun k => if k = 0 then 0 else c k) * E :=
    ((eq_exp_subst_ratLogSeries_iff c E).mp rfl).2
  have hlog : logDerivSeries E = PowerSeries.mk fun k => if k = 0 then 0 else c k := by
    rw [logDerivSeries, hODE, mul_assoc,
      PowerSeries.mul_invOfUnit E 1 (by simpa using hE0), mul_one]
  rw [unitLogDerivCoeffR, hlog, PowerSeries.coeff_mk]

theorem isIntExpOfLogCoeffs_int_iff (d : ℕ → ℤ) (A : PowerSeries ℤ) :
    IsIntExpOfLogCoeffs (fun n => (d n : ℚ)) A ↔
      PowerSeries.constantCoeff A = 1 ∧ ∀ n ≥ 1, unitLogDerivCoeff A n = d n := by
  rw [IsIntExpOfLogCoeffs, hasSum_ratExpTerm_ratLogSeries_iff_ode]
  let C_Z : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 0 else d n
  have hC_map : toRatPowerSeries C_Z =
      PowerSeries.mk fun n => if n = 0 then 0 else (d n : ℚ) := by
    ext n
    simp only [C_Z, toRatPowerSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk,
      Int.coe_castRingHom]
    split_ifs <;> simp
  have hconst : PowerSeries.constantCoeff (toRatPowerSeries A) = 1 ↔
      PowerSeries.constantCoeff A = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Int.coe_castRingHom,
      ← Int.cast_one (R := ℚ), Int.cast_injective.eq_iff]
  rw [hconst, ← hC_map, ← map_mul, ← map_eulerTheta, toRatPowerSeries_injective.eq_iff]
  refine and_congr_right fun hA0 => ?_
  constructor
  · intro hODE n hn
    have hlog : logDerivSeries A = C_Z := by
      rw [logDerivSeries, hODE, mul_assoc,
        PowerSeries.mul_invOfUnit A 1 (by simpa using hA0), mul_one]
    have hcoeff := congrArg (PowerSeries.coeff n) hlog
    simpa [unitLogDerivCoeff, logDerivSeries, C_Z, Nat.ne_of_gt hn] using hcoeff
  · intro hcoeff
    have hlog : logDerivSeries A = C_Z := by
      ext n
      cases n with
      | zero =>
        simp [C_Z, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ n =>
        simpa [C_Z, unitLogDerivCoeff, logDerivSeries] using hcoeff (n + 1) (Nat.succ_pos n)
    rw [← logDerivSeries_mul_self hA0, hlog]

theorem isIntExpOfLogCoeffs_iff_of_eq_intCast {c : ℕ → ℚ} (d : ℕ → ℤ)
    (hc : ∀ n ≥ 1, c n = (d n : ℚ)) (A : PowerSeries ℤ) :
    IsIntExpOfLogCoeffs c A ↔
      PowerSeries.constantCoeff A = 1 ∧ ∀ n ≥ 1, unitLogDerivCoeff A n = d n := by
  rw [IsIntExpOfLogCoeffs, ratLogSeries_congr hc]
  exact isIntExpOfLogCoeffs_int_iff d A

theorem isIntExpOfLogCoeffs_unitLogDerivCoeff (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f = 1) :
    IsIntExpOfLogCoeffs (fun n => (unitLogDerivCoeff f n : ℚ)) f :=
  (isIntExpOfLogCoeffs_int_iff (unitLogDerivCoeff f) f).mpr ⟨hf, fun _ _ => rfl⟩

/-- Master `K`-section `eulerTheta` divisibility equivalence over `[CommRing R] [HasUniqueDiv R]`. -/
theorem unitLogDerivCoeffR_eq_off_dvd_iff_existsUnique_expand_mul
    {R : Type*} [CommRing R] [HasUniqueDiv R] {K : ℕ} (hK : K ≠ 0)
    {A B : PowerSeries R} (hA : PowerSeries.constantCoeff A = 1)
    (hB : PowerSeries.constantCoeff B = 1) :
    (∀ n ≥ 1, ¬ (K ∣ n) → unitLogDerivCoeffR A n = unitLogDerivCoeffR B n) ↔
      ∃! F : PowerSeries R,
        PowerSeries.constantCoeff F = 1 ∧ A = PowerSeries.expand K hK F * B := by
  constructor
  · intro hoff
    let G : PowerSeries R := A * PowerSeries.invOfUnit B 1
    have hG0 : PowerSeries.constantCoeff G = 1 := by simp [G, hA]
    have hGB : G * B = A := by
      rw [mul_assoc, PowerSeries.invOfUnit_mul B 1 (by simpa using hB), mul_one]
    have hGlog_off : ∀ m : ℕ, ¬ (K ∣ m) → (logDerivSeries G).coeff m = 0 := by
      intro m hmK
      have hm1 : m ≥ 1 := by
        rcases eq_or_ne m 0 with rfl | hm0
        · exact absurd (dvd_zero K) hmK
        · exact Nat.pos_of_ne_zero hm0
      have hmul := unitLogDerivCoeffR_mul hG0 hB m
      rw [hGB] at hmul
      have heq := hoff m hm1 hmK
      change unitLogDerivCoeffR G m = 0
      linear_combination heq - hmul
    have hG_off : ∀ n : ℕ, ¬ (K ∣ n) → G.coeff n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hnK
        have hn0 : n ≠ 0 := fun h0 => hnK (h0 ▸ dvd_zero K)
        have hrec : (n : R) * G.coeff n = 0 := by
          rw [← coeff_eulerTheta, ← logDerivSeries_mul_self hG0, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          rcases eq_or_ne p.1 0 with hp1 | hp1
          · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logDerivSeries,
              zero_mul]
          · by_cases hp2K : K ∣ p.2
            · have hp1K : ¬ (K ∣ p.1) := fun h1 => hnK (hp ▸ dvd_add h1 hp2K)
              rw [hGlog_off p.1 hp1K, zero_mul]
            · rw [ih p.2 (by omega) hp2K, mul_zero]
        rw [← nsmul_eq_mul, ← smul_zero n] at hrec
        exact (smul_right_inj hn0).mp hrec
    let F : PowerSeries R := PowerSeries.mk fun m => G.coeff (K * m)
    have hF0 : PowerSeries.constantCoeff F = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
    have hexpF : PowerSeries.expand K hK F = G := by
      ext n
      rw [PowerSeries.coeff_expand K hK]
      split_ifs with hnK
      · obtain ⟨m, rfl⟩ := hnK
        rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hK), PowerSeries.coeff_mk]
      · exact (hG_off n hnK).symm
    refine ⟨F, ⟨hF0, by rw [hexpF, hGB]⟩, ?_⟩
    rintro F' ⟨_, hAF'⟩
    have hexpF' : PowerSeries.expand K hK F' = G := by
      calc
        PowerSeries.expand K hK F'
          = PowerSeries.expand K hK F' * (B * PowerSeries.invOfUnit B 1) := by
            rw [PowerSeries.mul_invOfUnit B 1 (by simpa using hB), mul_one]
        _ = (PowerSeries.expand K hK F' * B) * PowerSeries.invOfUnit B 1 := (mul_assoc _ _ _).symm
        _ = G := by rw [← hAF']
    ext m
    rw [← PowerSeries.coeff_expand_mul K hK F' m, hexpF', PowerSeries.coeff_mk]
  · rintro ⟨F, ⟨hF0, rfl⟩, _⟩ n _ hnK
    have hKF0 : PowerSeries.constantCoeff (PowerSeries.expand K hK F) = 1 := by
      rw [PowerSeries.constantCoeff_expand, hF0]
    rw [unitLogDerivCoeffR_mul hKF0 hB, unitLogDerivCoeffR_expand_of_not_dvd hK hF0 hnK, zero_add]

-- ============================================================================
-- Section 3. Unit Euler-Exponent Extraction & Universal `p`-Adic Integrality
-- ============================================================================

/-- Agreement of `f ∈ ℤ⟦q⟧` with `1 + e q^k` up to degree `k`. -/
def AgreesBelow (k : ℕ) (e : ℤ) (f : PowerSeries ℤ) : Prop :=
  PowerSeries.constantCoeff f = 1 ∧ (∀ d, 1 ≤ d → d < k → f.coeff d = 0) ∧ f.coeff k = e

theorem AgreesBelow.one {k : ℕ} (hk : 1 ≤ k) : AgreesBelow k 0 1 :=
  ⟨map_one _, fun d hd _ => by simp [Nat.ne_of_gt hd], by simp [Nat.ne_of_gt hk]⟩

theorem AgreesBelow.mul {k : ℕ} (hk : 1 ≤ k) {e₁ e₂ : ℤ} {f g : PowerSeries ℤ}
    (hf : AgreesBelow k e₁ f) (hg : AgreesBelow k e₂ g) :
    AgreesBelow k (e₁ + e₂) (f * g) := by
  rcases hf with ⟨hf0, hflow, hfk⟩
  rcases hg with ⟨hg0, hglow, hgk⟩
  refine ⟨by simp [hf0, hg0], ?_, ?_⟩
  · intro d hd1 hdk
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases eq_or_ne p.1 0 with hp1 | hp1
    · rw [hp1] at hp ⊢
      rw [hglow p.2 (by omega) (by omega), mul_zero]
    · rw [hflow p.1 (by omega) (by omega), zero_mul]
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    cases k with
    | zero => omega
    | succ m =>
      rw [Finset.sum_range_succ]
      have hhead : ∑ i ∈ Finset.range (m + 1),
          f.coeff i * g.coeff (m + 1 - i) = g.coeff (m + 1) := by
        rw [Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hf0, one_mul]
        · intro i hi hi0
          rw [Finset.mem_range] at hi
          rw [hflow i (by omega) (by omega), zero_mul]
        · intro h0
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
      rw [hhead, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_one,
        hfk, hgk, add_comm]

theorem AgreesBelow.pow {k : ℕ} (hk : 1 ≤ k) {e : ℤ} {f : PowerSeries ℤ}
    (hf : AgreesBelow k e f) (m : ℕ) : AgreesBelow k ((m : ℤ) * e) (f ^ m) := by
  induction m with
  | zero =>
    simpa using AgreesBelow.one hk
  | succ m ih =>
    have hmul := ih.mul hk hf
    push_cast
    ring_nf at hmul ⊢
    exact hmul

@[simp]
theorem eulerFactor_zero (k : ℕ) : eulerFactor k 0 = 1 :=
  rfl

theorem one_sub_X_pow_pow_eq_eulerFactor (k m : ℕ) :
    (1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ m = eulerFactor k (-(m : ℤ)) := by
  cases m <;> rfl

/-- Unit element `1 - X^k` in `(PowerSeries ℤ)ˣ` for `k ≠ 0`. -/
noncomputable def unitOneSubXPow {k : ℕ} (hk : k ≠ 0) : (PowerSeries ℤ)ˣ where
  val := 1 - PowerSeries.X ^ k
  inv := PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1
  val_inv := PowerSeries.mul_invOfUnit _ 1 (by simp [hk])
  inv_val := PowerSeries.invOfUnit_mul _ 1 (by simp [hk])

theorem eulerFactor_eq_unit_zpow {k : ℕ} (hk : k ≠ 0) (e : ℤ) :
    eulerFactor k e = (((unitOneSubXPow hk) ^ (-e) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  cases e with
  | ofNat m =>
    change (PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1) ^ m =
      (((unitOneSubXPow hk) ^ (-(m : ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl
  | negSucc m =>
    change (1 - PowerSeries.X ^ k) ^ (m + 1) =
      (((unitOneSubXPow hk) ^ (-Int.negSucc m) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
    have hneg : -Int.negSucc m = ((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl

theorem eulerFactor_add {k : ℕ} (hk : k ≠ 0) (e₁ e₂ : ℤ) :
    eulerFactor k (e₁ + e₂) = eulerFactor k e₁ * eulerFactor k e₂ := by
  rw [eulerFactor_eq_unit_zpow hk, eulerFactor_eq_unit_zpow hk, eulerFactor_eq_unit_zpow hk,
    neg_add, zpow_add, Units.val_mul]

theorem eulerFactor_mul_neg {k : ℕ} (hk : k ≠ 0) (e : ℤ) :
    eulerFactor k e * eulerFactor k (-e) = 1 := by
  rw [← eulerFactor_add hk, add_neg_cancel, eulerFactor_zero]

@[simp]
theorem constantCoeff_eulerFactor {k : ℕ} (hk : k ≠ 0) (e : ℤ) :
    PowerSeries.constantCoeff (eulerFactor k e) = 1 := by
  cases e with
  | ofNat m => simp [eulerFactor]
  | negSucc m => simp [eulerFactor, hk]

theorem agreesBelow_eulerFactor {k : ℕ} (hk : 1 ≤ k) (e : ℤ) :
    AgreesBelow k e (eulerFactor k e) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hbase : AgreesBelow k (-1) (1 - PowerSeries.X ^ k : PowerSeries ℤ) := by
    refine ⟨by simp [hk0], ?_, ?_⟩
    · intro d hd1 hdk
      rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.ne_of_gt hd1),
        PowerSeries.coeff_X_pow, ite_eq_right (Nat.ne_of_lt hdk), sub_zero]
    · rw [map_sub, PowerSeries.coeff_one, ite_eq_right hk0, PowerSeries.coeff_X_pow,
        ite_eq_left rfl, zero_sub]
  have hinv : AgreesBelow k 1
      (PowerSeries.invOfUnit (1 - PowerSeries.X ^ k : PowerSeries ℤ) 1) := by
    let v : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X ^ k : PowerSeries ℤ) 1
    have hv0 : PowerSeries.constantCoeff v = 1 := by simp [v]
    have hmul : (1 - PowerSeries.X ^ k : PowerSeries ℤ) * v = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp [hk0])
    refine ⟨hv0, ?_, ?_⟩
    · intro d hd1 hdk
      have hd := congrArg (PowerSeries.coeff d) hmul
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (Nat.not_le_of_gt hdk), sub_zero, PowerSeries.coeff_one,
        ite_eq_right (Nat.ne_of_gt hd1)] at hd
      exact hd
    · have hd := congrArg (PowerSeries.coeff k) hmul
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hv0,
        PowerSeries.coeff_one, ite_eq_right hk0] at hd
      exact sub_eq_zero.mp hd
  cases e with
  | ofNat m =>
    simpa [eulerFactor] using hinv.pow hk m
  | negSucc m =>
    have hp : AgreesBelow k (((m + 1 : ℕ) : ℤ) * (-1))
        ((1 - PowerSeries.X ^ k : PowerSeries ℤ) ^ (m + 1)) := hbase.pow hk (m + 1)
    have hexp : ((m + 1 : ℕ) : ℤ) * (-1) = Int.negSucc m := by omega
    rw [hexp] at hp
    exact hp

theorem le_order_one_sub_eulerFactor {k : ℕ} (hk : 1 ≤ k) (e : ℤ) :
    (k : ℕ∞) ≤ (1 - eulerFactor k e).order := by
  rcases agreesBelow_eulerFactor hk e with ⟨hc0, hlow, _⟩
  refine PowerSeries.nat_le_order _ k fun d hdk => ?_
  cases d with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, hc0, sub_self]
  | succ d =>
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero d),
      hlow (d + 1) (Nat.succ_pos d) hdk, sub_zero]

theorem unitLogDerivCoeff_one_sub_X_pow {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    unitLogDerivCoeff (1 - PowerSeries.X ^ k) n = if k ∣ n then -(k : ℤ) else 0 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  let S : PowerSeries ℤ := PowerSeries.mk fun m => if m = 0 then 0 else if k ∣ m then -(k : ℤ) else 0
  have hS : S * (1 - PowerSeries.X ^ k) = eulerTheta (1 - PowerSeries.X ^ k) := by
    ext m
    rw [mul_sub, mul_one, map_sub, mul_comm S, PowerSeries.coeff_X_pow_mul', coeff_eulerTheta,
      PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hk0]
    · rw [ite_eq_right hm0, ite_eq_right hm0, zero_sub]
      by_cases hkm : k ≤ m
      · rw [ite_eq_left hkm, PowerSeries.coeff_mk]
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · simp
        · have hsub0 : m - k ≠ 0 := by omega
          rw [ite_eq_right hsub0, ite_eq_right (Nat.ne_of_gt hlt), neg_zero, mul_zero]
          have hdvd_iff : k ∣ m ↔ k ∣ (m - k) :=
            ⟨fun h => Nat.dvd_sub h (dvd_refl k),
              fun h => by simpa [Nat.sub_add_cancel hkm] using dvd_add h (dvd_refl k)⟩
          by_cases hdvd : k ∣ m
          · rw [ite_eq_left hdvd, ite_eq_left (hdvd_iff.mp hdvd), sub_self]
          · rw [ite_eq_right hdvd, ite_eq_right (mt hdvd_iff.mpr hdvd), sub_self]
      · have hnotdvd : ¬ (k ∣ m) := fun hd => hkm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd)
        have hne : m ≠ k := by omega
        rw [ite_eq_right hkm, ite_eq_right hnotdvd, ite_eq_right hne, sub_zero, neg_zero, mul_zero]
  have hlog : logDerivSeries (1 - PowerSeries.X ^ k) = S := by
    rw [logDerivSeries, ← hS, mul_assoc,
      PowerSeries.mul_invOfUnit _ 1 (by simp [hk0]), mul_one]
  have hc := congrArg (PowerSeries.coeff n) hlog
  simpa [unitLogDerivCoeff, logDerivSeries, S, Nat.ne_of_gt hn] using hc

theorem unitLogDerivCoeff_eulerFactor {k : ℕ} (hk : 1 ≤ k) (e : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    unitLogDerivCoeff (eulerFactor k e) n = if k ∣ n then (k : ℤ) * e else 0 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hu0 : PowerSeries.constantCoeff (1 - PowerSeries.X ^ k : PowerSeries ℤ) = 1 := by
    simp [hk0]
  have hinv0 : PowerSeries.constantCoeff
      (PowerSeries.invOfUnit (1 - PowerSeries.X ^ k : PowerSeries ℤ) 1) = 1 := by simp
  cases e with
  | ofNat m =>
    change unitLogDerivCoeffR ((PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1) ^ m) n =
      if k ∣ n then (k : ℤ) * (m : ℤ) else 0
    rw [unitLogDerivCoeffR_pow hinv0, unitLogDerivCoeffR_invOfUnit hu0,
      unitLogDerivCoeffR_int, unitLogDerivCoeff_one_sub_X_pow hk hn]
    split_ifs <;> ring
  | negSucc m =>
    change unitLogDerivCoeffR ((1 - PowerSeries.X ^ k) ^ (m + 1)) n =
      if k ∣ n then (k : ℤ) * Int.negSucc m else 0
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, unitLogDerivCoeffR_pow hu0, unitLogDerivCoeffR_int,
      unitLogDerivCoeff_one_sub_X_pow hk hn]
    split_ifs <;> ring

/-- Canonical infinite Euler product `∏_{k ≥ 1} (1 - q^k)^(-e(k))` in `ℤ⟦q⟧`. -/
noncomputable def eulerProductSeries (e : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    (∏ k ∈ Finset.range d, eulerFactor (k + 1) (e (k + 1))).coeff d

theorem coeff_prod_eulerFactor_eq_range {e : ℕ → ℤ} {d N : ℕ} (hdN : d ≤ N)
    {s : Finset ℕ} (hs : Finset.range N ⊆ s) :
    (∏ k ∈ s, eulerFactor (k + 1) (e (k + 1))).coeff d =
      (∏ k ∈ Finset.range N, eulerFactor (k + 1) (e (k + 1))).coeff d := by
  have hprod : (∏ k ∈ s, eulerFactor (k + 1) (e (k + 1))) =
      (∏ k ∈ Finset.range N, eulerFactor (k + 1) (e (k + 1))) *
        ∏ k ∈ s \ Finset.range N, (1 - (1 - eulerFactor (k + 1) (e (k + 1)))) := by
    have hsub : ∀ k, 1 - (1 - eulerFactor (k + 1) (e (k + 1))) =
        eulerFactor (k + 1) (e (k + 1)) := fun _ => sub_sub_cancel _ _
    simp_rw [hsub]
    rw [mul_comm, Finset.prod_sdiff hs]
  rw [hprod]
  refine PowerSeries.coeff_mul_prod_one_sub_of_lt_order d (s \ Finset.range N) _ _ ?_
  intro k hk
  rw [Finset.mem_sdiff, Finset.mem_range] at hk
  have hlt : (d : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : d < k + 1)
  exact lt_of_lt_of_le hlt (le_order_one_sub_eulerFactor (Nat.succ_pos k) (e (k + 1)))

theorem hasProd_eulerFactor_eulerProductSeries (e : ℕ → ℤ) :
    HasProd (fun k : ℕ => eulerFactor (k + 1) (e (k + 1))) (eulerProductSeries e) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ]
  intro d
  apply tendsto_nhds_of_eventually_eq
  have hall : ∀ᶠ s : Finset ℕ in (SummationFilter.unconditional ℕ).filter,
      Finset.range d ⊆ s :=
    Filter.Eventually.filter_mono SummationFilter.le_atTop
      (Filter.eventually_ge_atTop (Finset.range d))
  filter_upwards [hall] with s hs
  rw [eulerProductSeries, PowerSeries.coeff_mk]
  exact coeff_prod_eulerFactor_eq_range le_rfl hs

theorem coeff_of_hasProd_eulerFactor {e : ℕ → ℤ} {P : PowerSeries ℤ}
    (hP : HasProd (fun k : ℕ => eulerFactor (k + 1) (e (k + 1))) P)
    {d N : ℕ} (hdN : d ≤ N) :
    P.coeff d = (∏ k ∈ Finset.range N, eulerFactor (k + 1) (e (k + 1))).coeff d := by
  have hEq : P = eulerProductSeries e := hP.unique (hasProd_eulerFactor_eulerProductSeries e)
  rw [hEq, eulerProductSeries, PowerSeries.coeff_mk]
  exact (coeff_prod_eulerFactor_eq_range (e := e) (le_refl d) (Finset.range_mono hdN)).symm

theorem constantCoeff_of_hasProd_eulerFactor {e : ℕ → ℤ} {P : PowerSeries ℤ}
    (hP : HasProd (fun k : ℕ => eulerFactor (k + 1) (e (k + 1))) P) :
    PowerSeries.constantCoeff P = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_of_hasProd_eulerFactor hP (le_refl 0), Finset.range_zero, Finset.prod_empty,
    PowerSeries.coeff_one, ite_eq_left rfl]

@[simp]
theorem constantCoeff_eulerProductSeries (e : ℕ → ℤ) :
    PowerSeries.constantCoeff (eulerProductSeries e) = 1 :=
  constantCoeff_of_hasProd_eulerFactor (hasProd_eulerFactor_eulerProductSeries e)

theorem unitLogDerivCoeff_eq_of_coeff_eq_le {f g : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) {N : ℕ}
    (heq : ∀ d ≤ N, f.coeff d = g.coeff d) {n : ℕ} (hnN : n ≤ N) :
    unitLogDerivCoeff f n = unitLogDerivCoeff g n := by
  have hg : PowerSeries.constantCoeff g = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← heq 0 (Nat.zero_le N),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  have hord : ((N + 1 : ℕ) : ℕ∞) ≤ (f - g).order :=
    PowerSeries.nat_le_order _ (N + 1) fun d hd => by
      rw [map_sub, heq d (Nat.lt_succ_iff.mp hd), sub_self]
  have hinv_diff : PowerSeries.invOfUnit g 1 - PowerSeries.invOfUnit f 1 =
      (f - g) * (PowerSeries.invOfUnit f 1 * PowerSeries.invOfUnit g 1) := by
    calc
      PowerSeries.invOfUnit g 1 - PowerSeries.invOfUnit f 1
        = (f * PowerSeries.invOfUnit f 1) * PowerSeries.invOfUnit g 1 -
            PowerSeries.invOfUnit f 1 * (g * PowerSeries.invOfUnit g 1) := by
          rw [PowerSeries.mul_invOfUnit f 1 (by simpa using hf),
            PowerSeries.mul_invOfUnit g 1 (by simpa using hg), one_mul, mul_one]
      _ = (f - g) * (PowerSeries.invOfUnit f 1 * PowerSeries.invOfUnit g 1) := by ring
  have hinv_eq : ∀ d ≤ N,
      (PowerSeries.invOfUnit f 1).coeff d = (PowerSeries.invOfUnit g 1).coeff d := by
    intro d hd
    have hdN1 : (d : ℕ∞) < ((N + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le hd
    have hlt : (d : ℕ∞) < (PowerSeries.invOfUnit g 1 - PowerSeries.invOfUnit f 1).order := by
      rw [hinv_diff]
      exact lt_of_lt_of_le hdN1 (le_trans (le_add_right hord) (PowerSeries.le_order_mul _ _))
    have hsub0 := PowerSeries.coeff_of_lt_order d hlt
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0.symm
  rw [unitLogDerivCoeff, unitLogDerivCoeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_eulerTheta, coeff_eulerTheta, heq p.1 (by omega), hinv_eq p.2 (by omega)]

theorem unitLogDerivCoeff_finset_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) (n : ℕ) :
    unitLogDerivCoeff (∏ i ∈ s, f i) n = ∑ i ∈ s, unitLogDerivCoeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [← unitLogDerivCoeffR_int]
  | insert a s ha ih =>
    have ha0 : PowerSeries.constantCoeff (f a) = 1 := hf a (Finset.mem_insert_self a s)
    have hs0 : PowerSeries.constantCoeff (∏ i ∈ s, f i) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, ← unitLogDerivCoeffR_int, unitLogDerivCoeffR_mul ha0 hs0,
      unitLogDerivCoeffR_int, unitLogDerivCoeffR_int,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

theorem unitLogDerivCoeff_of_hasProd_eulerFactor {e : ℕ → ℤ} {P : PowerSeries ℤ}
    (hP : HasProd (fun k : ℕ => eulerFactor (k + 1) (e (k + 1))) P) {n : ℕ} (hn : 1 ≤ n) :
    unitLogDerivCoeff P n = ∑ d ∈ n.divisors, (d : ℤ) * e d := by
  have hP0 : PowerSeries.constantCoeff P = 1 := constantCoeff_of_hasProd_eulerFactor hP
  rw [unitLogDerivCoeff_eq_of_coeff_eq_le hP0
    (fun d hd => coeff_of_hasProd_eulerFactor hP hd) (le_refl n)]
  rw [unitLogDerivCoeff_finset_prod (Finset.range n) _
    (fun k _ => constantCoeff_eulerFactor (Nat.succ_ne_zero k) (e (k + 1))) n]
  have hsum : ∑ k ∈ Finset.range n, unitLogDerivCoeff (eulerFactor (k + 1) (e (k + 1))) n =
      ∑ d ∈ Finset.Icc 1 n, (if d ∣ n then (d : ℤ) * e d else 0) := by
    trans ∑ k ∈ Finset.range n,
        (if (k + 1) ∣ n then ((k + 1 : ℕ) : ℤ) * e (k + 1) else 0)
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact unitLogDerivCoeff_eulerFactor (Nat.succ_pos k) (e (k + 1)) hn
    · symm
      refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_Icc] at hd
        rw [Finset.mem_range]
        omega
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_Icc] at hd₁ hd₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd
        rw [Finset.mem_Icc] at hd
        rw [Nat.sub_add_cancel hd.1]
  have hdiv_eq : (Finset.Icc 1 n).filter (· ∣ n) = n.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨⟨_, _⟩, hdvd⟩ => ⟨hdvd, by omega⟩, fun ⟨hdvd, _⟩ => ?_⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn, Nat.le_of_dvd hn hdvd⟩, hdvd⟩
  rw [hsum, ← Finset.sum_filter, hdiv_eq]

theorem unitLogDerivCoeff_eulerProductSeries (e : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    unitLogDerivCoeff (eulerProductSeries e) n = ∑ d ∈ n.divisors, (d : ℤ) * e d :=
  unitLogDerivCoeff_of_hasProd_eulerFactor (e := e) (hasProd_eulerFactor_eulerProductSeries e) hn

/-- Recursive remainder in Euler-exponent extraction from `f ∈ 1 + qℤ⟦q⟧`. -/
noncomputable def eulerExtractRem (f : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => f
  | k + 1 =>
    eulerExtractRem f k * eulerFactor (k + 1) (-((eulerExtractRem f k).coeff (k + 1)))

/-- Extracted integer Euler exponents `b : ℕ → ℤ` (`b 0 = 0`) for `f ∈ 1 + qℤ⟦q⟧`. -/
noncomputable def eulerExtractExp (f : PowerSeries ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => (eulerExtractRem f k).coeff (k + 1)

theorem eulerExtractRem_spec (f : PowerSeries ℤ) (hf : PowerSeries.constantCoeff f = 1) (k : ℕ) :
    PowerSeries.constantCoeff (eulerExtractRem f k) = 1 ∧
      (∀ d, 1 ≤ d → d ≤ k → (eulerExtractRem f k).coeff d = 0) ∧
      eulerExtractRem f k *
          (∏ j ∈ Finset.range k, eulerFactor (j + 1) (eulerExtractExp f (j + 1))) =
        f := by
  induction k with
  | zero =>
    refine ⟨hf, fun d hd1 hd0 => by omega, ?_⟩
    simp [eulerExtractRem]
  | succ k ih =>
    rcases ih with ⟨hk0, hklow, hkprod⟩
    let g := eulerExtractRem f k
    let bk := g.coeff (k + 1)
    have hag_g : AgreesBelow (k + 1) bk g :=
      ⟨hk0, fun d hd1 hdk => hklow d hd1 (Nat.lt_succ_iff.mp hdk), rfl⟩
    have hag_ef : AgreesBelow (k + 1) (-bk) (eulerFactor (k + 1) (-bk)) :=
      agreesBelow_eulerFactor (Nat.succ_pos k) (-bk)
    have hag_next := hag_g.mul (Nat.succ_pos k) hag_ef
    rw [add_neg_cancel] at hag_next
    rcases hag_next with ⟨hnext0, hnext_lt, hnext_eq⟩
    refine ⟨hnext0, ?_, ?_⟩
    · intro d hd1 hdk1
      rcases lt_or_eq_of_le hdk1 with hlt | rfl
      · exact hnext_lt d hd1 hlt
      · exact hnext_eq
    · rw [Finset.prod_range_succ, eulerExtractRem, eulerExtractExp]
      calc
        (g * eulerFactor (k + 1) (-bk)) *
            ((∏ j ∈ Finset.range k, eulerFactor (j + 1) (eulerExtractExp f (j + 1))) *
              eulerFactor (k + 1) bk)
          = g * (eulerFactor (k + 1) (-bk) * eulerFactor (k + 1) bk) *
              (∏ j ∈ Finset.range k, eulerFactor (j + 1) (eulerExtractExp f (j + 1))) := by ring
        _ = g * (∏ j ∈ Finset.range k, eulerFactor (j + 1) (eulerExtractExp f (j + 1))) := by
          rw [mul_comm (eulerFactor (k + 1) (-bk)), eulerFactor_mul_neg (Nat.succ_ne_zero k) bk,
            mul_one]
        _ = f := hkprod

theorem hasProd_eulerExtractExp (f : PowerSeries ℤ) (hf : PowerSeries.constantCoeff f = 1) :
    HasProd (fun k : ℕ => eulerFactor (k + 1) (eulerExtractExp f (k + 1))) f := by
  suffices heq : f = eulerProductSeries (eulerExtractExp f) by
    exact (congrArg (HasProd (fun k : ℕ => eulerFactor (k + 1) (eulerExtractExp f (k + 1))))
      heq.symm).mp (hasProd_eulerFactor_eulerProductSeries (eulerExtractExp f))
  ext d
  rcases eulerExtractRem_spec f hf d with ⟨hr0, hrlow, hrprod⟩
  conv_lhs => rw [← hrprod]
  rw [eulerProductSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single 0]
  · dsimp only
    rw [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hr0, one_mul]
  · intro i hi hi0
    dsimp only
    rw [Finset.mem_range] at hi
    rw [hrlow i (by omega) (by omega), zero_mul]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0

theorem eq_of_sum_divisors_mul_eq {b₁ b₂ : ℕ → ℤ}
    (hsum : ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ n.divisors, (d : ℤ) * b₁ d = ∑ d ∈ n.divisors, (d : ℤ) * b₂ d) :
    ∀ k : ℕ, 1 ≤ k → b₁ k = b₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1
    have hkdiv : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩
    have h1 := Finset.add_sum_erase k.divisors (fun d => (d : ℤ) * b₁ d) hkdiv
    have h2 := Finset.add_sum_erase k.divisors (fun d => (d : ℤ) * b₂ d) hkdiv
    have herase : ∑ d ∈ k.divisors.erase k, (d : ℤ) * b₁ d =
        ∑ d ∈ k.divisors.erase k, (d : ℤ) * b₂ d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_erase, Nat.mem_divisors] at hd
      have hdle : d ≤ k := Nat.le_of_dvd hk1 hd.2.1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.2.1 hk1
      rw [ih d (lt_of_le_of_ne hdle hd.1) hd1]
    have htot := hsum k hk1
    have hmul : (k : ℤ) * b₁ k = (k : ℤ) * b₂ k := by
      linear_combination h1 + htot - h2 - herase
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hk1)) hmul

theorem existsUnique_eulerExponents (f : PowerSeries ℤ) (hf : PowerSeries.constantCoeff f = 1) :
    ∃! b : ℕ → ℤ,
      b 0 = 0 ∧
        HasProd (fun k : ℕ => eulerFactor (k + 1) (b (k + 1))) f ∧
        ∀ n ≥ 1, unitLogDerivCoeff f n = ∑ d ∈ n.divisors, (d : ℤ) * b d := by
  have hprod := hasProd_eulerExtractExp f hf
  have hf_sum : ∀ n : ℕ, 1 ≤ n →
      unitLogDerivCoeff f n = ∑ d ∈ n.divisors, (d : ℤ) * eulerExtractExp f d :=
    fun _ hn => unitLogDerivCoeff_of_hasProd_eulerFactor (e := eulerExtractExp f) hprod hn
  refine ⟨eulerExtractExp f, ⟨rfl, hprod, hf_sum⟩, ?_⟩
  rintro b' ⟨hb'0, _, hb'sum⟩
  have heq := eq_of_sum_divisors_mul_eq
    (fun n hn => (hb'sum n hn).symm.trans (hf_sum n hn))
  ext k
  cases k with
  | zero => exact hb'0
  | succ k => exact heq (k + 1) (Nat.succ_pos k)

theorem sum_divisors_prime_pow_mul {α : Type*} [AddCommMonoid α] {p : ℕ} (hp : Nat.Prime p)
    (a : ℕ) {u : ℕ} (hpu : ¬ p ∣ u) (g : ℕ → α) :
    ∑ d ∈ (p ^ a * u).divisors, g d =
      ∑ v ∈ u.divisors, ∑ i ∈ Finset.range (a + 1), g (p ^ i * v) := by
  have hcop : (p ^ a).Coprime u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left a
  rw [hcop.divisors_mul, Finset.sum_map]
  change ∑ x ∈ ((p ^ a).divisors ×ˢ u.divisors).attach, g (x.val.1 * x.val.2) = _
  rw [Finset.sum_attach ((p ^ a).divisors ×ˢ u.divisors) (fun y : ℕ × ℕ => g (y.1 * y.2)),
    Finset.sum_product_right, Nat.divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_map]
  rfl

theorem factorization_prime_pow_mul_of_not_dvd {p : ℕ} (hp : Nat.Prime p) (i : ℕ) {v : ℕ}
    (hpv : ¬ p ∣ v) : (p ^ i * v).factorization p = i := by
  have hv0 : v ≠ 0 := fun h0 => hpv (h0 ▸ dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero i hp.ne_zero) hv0, Finsupp.add_apply,
    Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hpv, add_zero]

/-- Universal `p`-adic Euler-exponent transform `E_p(b, k)` (`k = p^a * v`, `p ∤ v`). -/
def pAdicEulerExp (p : ℕ) (b : ℕ → ℤ) (k : ℕ) : ℤ :=
  let a := k.factorization p
  let v := ordCompl[p] k
  ((p : ℤ) ^ (a + 1)) * b k +
    ((p : ℤ) - 1) * ∑ j ∈ Finset.range a, ((p : ℤ) ^ j) * b (p ^ j * v)

theorem pAdicEulerExp_telescoping (p : ℤ) (x : ℕ → ℤ) (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1),
      (p ^ (i + 1) * x i + (p - 1) * p ^ i * ∑ j ∈ Finset.range i, x j) =
      p ^ (a + 1) * ∑ j ∈ Finset.range (a + 1), x j := by
  induction a with
  | zero =>
    simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := x) (a + 1)]
    ring

/-- 12. Universal `p`-Adic Transform Theorem (matching `Challenge.lean` Theorem 12). -/
theorem universal_p_adic_hanna_transform (p : ℕ) (hp : Nat.Prime p) (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f = 1) :
    ∃! H : PowerSeries ℤ,
      IsIntExpOfLogCoeffs
        (fun n => (unitLogDerivCoeff f n * ((p : ℤ) ^ (n.factorization p + 1)) : ℚ)) H ∧
        ∃ M : PowerSeries ℤ,
          PowerSeries.constantCoeff M = 1 ∧
            H = PowerSeries.expand p hp.ne_zero M * f ^ p := by
  let b := eulerExtractExp f
  have hfb : HasProd (fun k => eulerFactor (k + 1) (b (k + 1))) f := hasProd_eulerExtractExp f hf
  let H₀ := eulerProductSeries (pAdicEulerExp p b)
  have hH₀_const : PowerSeries.constantCoeff H₀ = 1 := constantCoeff_eulerProductSeries _
  have hH₀_log : ∀ n ≥ 1,
      unitLogDerivCoeff H₀ n = unitLogDerivCoeff f n * ((p : ℤ) ^ (n.factorization p + 1)) := by
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    let a := n.factorization p
    let u := ordCompl[p] n
    have hnu : p ^ a * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn0
    rw [unitLogDerivCoeff_eulerProductSeries (pAdicEulerExp p b) hn,
      unitLogDerivCoeff_of_hasProd_eulerFactor (e := b) hfb hn]
    conv_lhs => rw [← hnu]
    rw [← hnu, factorization_prime_pow_mul_of_not_dvd hp a hpu,
      sum_divisors_prime_pow_mul hp a hpu, sum_divisors_prime_pow_mul hp a hpu,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Nat.mem_divisors] at hv
    have hpv : ¬ p ∣ v := fun hd => hpu (dvd_trans hd hv.1)
    have hinner : ∀ i : ℕ,
        ((p ^ i * v : ℕ) : ℤ) * pAdicEulerExp p b (p ^ i * v) =
          (v : ℤ) * (((p : ℤ) ^ (i + 1)) * (((p : ℤ) ^ i) * b (p ^ i * v)) +
            ((p : ℤ) - 1) * ((p : ℤ) ^ i) *
              ∑ j ∈ Finset.range i, ((p : ℤ) ^ j) * b (p ^ j * v)) := by
      intro i
      have hord : ordCompl[p] (p ^ i * v) = v := Nat.ordCompl_pow_mul_of_not_dvd i hp hpv
      have hfac : (p ^ i * v).factorization p = i := factorization_prime_pow_mul_of_not_dvd hp i hpv
      unfold pAdicEulerExp
      dsimp only
      rw [hord, hfac]
      push_cast
      ring
    simp_rw [hinner, ← Finset.mul_sum,
      pAdicEulerExp_telescoping (p : ℤ) (fun j => ((p : ℤ) ^ j) * b (p ^ j * v)) a]
    have hrhs :
        (∑ j ∈ Finset.range (a + 1), ((p ^ j * v : ℕ) : ℤ) * b (p ^ j * v)) *
          (p : ℤ) ^ (a + 1) =
        (v : ℤ) * ((p : ℤ) ^ (a + 1) *
          ∑ j ∈ Finset.range (a + 1), (p : ℤ) ^ j * b (p ^ j * v)) := by
      have hpull : ∑ j ∈ Finset.range (a + 1), ((p ^ j * v : ℕ) : ℤ) * b (p ^ j * v) =
          (v : ℤ) * ∑ j ∈ Finset.range (a + 1), (p : ℤ) ^ j * b (p ^ j * v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hpull]
      ring
    exact hrhs.symm
  have hH₀_exp : IsIntExpOfLogCoeffs
      (fun n => (unitLogDerivCoeff f n * ((p : ℤ) ^ (n.factorization p + 1)) : ℚ)) H₀ := by
    refine (isIntExpOfLogCoeffs_iff_of_eq_intCast
      (fun n => unitLogDerivCoeff f n * ((p : ℤ) ^ (n.factorization p + 1)))
      (fun n _ => ?_) H₀).mpr ⟨hH₀_const, hH₀_log⟩
    push_cast
    rfl
  have hfp_const : PowerSeries.constantCoeff (f ^ p) = 1 := by simp [hf]
  have hexM : ∃! M : PowerSeries ℤ,
      PowerSeries.constantCoeff M = 1 ∧ H₀ = PowerSeries.expand p hp.ne_zero M * f ^ p := by
    rw [← unitLogDerivCoeffR_eq_off_dvd_iff_existsUnique_expand_mul hp.ne_zero hH₀_const hfp_const]
    intro n hn hpn
    rw [unitLogDerivCoeffR_pow hf, unitLogDerivCoeffR_int, unitLogDerivCoeffR_int,
      hH₀_log n hn, Nat.factorization_eq_zero_of_not_dvd hpn, zero_add, pow_one, mul_comm]
  rcases hexM with ⟨M₀, hM₀, _⟩
  refine ⟨H₀, ⟨hH₀_exp, ⟨M₀, hM₀⟩⟩, ?_⟩
  rintro H' ⟨hH'_exp, _⟩
  exact toRatPowerSeries_injective (hH'_exp.unique hH₀_exp)

/-- 13. Universal 2-Adic Quadrasection Law (matching `Challenge.lean` Theorem 13). -/
theorem universal_two_adic_quadrasection (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f = 1) :
    (∃! H : PowerSeries ℤ,
      IsIntExpOfLogCoeffs
        (fun n => (unitLogDerivCoeff f n * (2 * (a006519 n : ℤ)) : ℚ)) H) ∧
      ∀ H : PowerSeries ℤ,
        IsIntExpOfLogCoeffs
          (fun n => (unitLogDerivCoeff f n * (2 * (a006519 n : ℤ)) : ℚ)) H →
          ∃! G : PowerSeries ℤ,
            PowerSeries.constantCoeff G = 1 ∧
              H = PowerSeries.expand 4 (Nat.succ_ne_zero 3) G *
                (f ^ 3 * PowerSeries.evalNegHom f) := by
  have hiff2 : ∀ A : PowerSeries ℤ,
      IsIntExpOfLogCoeffs (fun n => (unitLogDerivCoeff f n * (2 * (a006519 n : ℤ)) : ℚ)) A ↔
        PowerSeries.constantCoeff A = 1 ∧
          ∀ n ≥ 1, unitLogDerivCoeff A n = unitLogDerivCoeff f n * (2 * (a006519 n : ℤ)) := by
    intro A
    refine isIntExpOfLogCoeffs_iff_of_eq_intCast
      (fun n => unitLogDerivCoeff f n * (2 * (a006519 n : ℤ))) (fun n _ => ?_) A
    push_cast
    rfl
  have huniv := universal_p_adic_hanna_transform 2 Nat.prime_two f hf
  rcases huniv with ⟨H₀, ⟨hH₀_exp, _⟩, _⟩
  have hlog_eq :
      ratLogSeries (fun n => (unitLogDerivCoeff f n * ((2 : ℤ) ^ (n.factorization 2 + 1)) : ℚ)) =
      ratLogSeries (fun n => (unitLogDerivCoeff f n * (2 * (a006519 n : ℤ)) : ℚ)) := by
    refine ratLogSeries_congr fun n _ => ?_
    simp [a006519, pow_succ']
  have hH₀_exp' : IsIntExpOfLogCoeffs
      (fun n => (unitLogDerivCoeff f n * (2 * (a006519 n : ℤ)) : ℚ)) H₀ := by
    rwa [IsIntExpOfLogCoeffs, ← hlog_eq]
  refine ⟨existsUnique_of_isIntExpOfLogCoeffs hH₀_exp', ?_⟩
  intro H hH
  rcases (hiff2 H).mp hH with ⟨hH0, hHlog⟩
  let B := f ^ 3 * PowerSeries.evalNegHom f
  have hf3 : PowerSeries.constantCoeff (f ^ 3) = 1 := by simp [hf]
  have hfneg : PowerSeries.constantCoeff (PowerSeries.evalNegHom f) = 1 := by
    rw [PowerSeries.evalNegHom, constantCoeff_rescale_apply, hf]
  have hB0 : PowerSeries.constantCoeff B = 1 := by simp [B, hf3, hfneg]
  rw [← unitLogDerivCoeffR_eq_off_dvd_iff_existsUnique_expand_mul (Nat.succ_ne_zero 3) hH0 hB0]
  intro n hn hn4
  rw [unitLogDerivCoeffR_int, hHlog n hn, unitLogDerivCoeffR_mul hf3 hfneg,
    unitLogDerivCoeffR_pow hf, unitLogDerivCoeffR_evalNegHom hf, unitLogDerivCoeffR_int]
  by_cases hn2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn2
    have hm2 : ¬ (2 ∣ m) := by
      rintro ⟨r, rfl⟩
      exact hn4 ⟨r, by ring⟩
    have hfac : (2 * m).factorization 2 = 1 := by
      simpa [pow_one] using factorization_prime_pow_mul_of_not_dvd Nat.prime_two 1 hm2
    have heven : (-1 : ℤ) ^ (2 * m) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    rw [a006519, hfac, heven]
    norm_num
    ring
  · have hfac : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hn2
    have hodd : Odd n := Nat.not_even_iff_odd.mp (mt Even.two_dvd hn2)
    rw [a006519, hfac, hodd.neg_one_pow]
    norm_num
    ring

-- ============================================================================
-- Section 4. 2-Adic & 3-Adic `a002129` Arithmetic, Euler Products & Theorem 8
-- ============================================================================

theorem a002129_eq_sum_divisors (n : ℕ) :
    a002129 n = ∑ d ∈ n.divisors, (d : ℤ) * (if d % 2 = 1 then (1 : ℤ) else -1) := by
  rw [a002129]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem sum_signed_two_pow (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1),
      ((2 : ℤ) ^ i * if i = 0 then (1 : ℤ) else -1) = 3 - (2 : ℤ) ^ (a + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_right (Nat.succ_ne_zero a)]
    ring

theorem a002129_two_pow_mul_of_not_dvd (a : ℕ) {m : ℕ} (hm : ¬ 2 ∣ m) :
    a002129 (2 ^ a * m) = (3 - (2 : ℤ) ^ (a + 1)) * ∑ d ∈ m.divisors, (d : ℤ) := by
  rw [a002129, sum_divisors_prime_pow_mul Nat.prime_two a hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Nat.mem_divisors] at hv
  have hv2 : ¬ 2 ∣ v := fun hd => hm (dvd_trans hd hv.1)
  have hvmod : v % 2 = 1 := by omega
  have hinner : ∑ i ∈ Finset.range (a + 1),
      (if (2 ^ i * v) % 2 = 1 then ((2 ^ i * v : ℕ) : ℤ) else -((2 ^ i * v : ℕ) : ℤ)) =
      (∑ i ∈ Finset.range (a + 1), ((2 : ℤ) ^ i * if i = 0 then (1 : ℤ) else -1)) * (v : ℤ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i with
    | zero =>
      simp [hvmod]
    | succ i =>
      have hmod0 : (2 ^ (i + 1) * v) % 2 = 0 := by
        rw [pow_succ', mul_assoc, Nat.mul_mod_right]
      rw [ite_eq_right (by omega : (2 ^ (i + 1) * v) % 2 ≠ 1),
        ite_eq_right (Nat.succ_ne_zero i)]
      push_cast
      ring
  rw [hinner, sum_signed_two_pow]

theorem a002129_two_pow_mul (a : ℕ) {m : ℕ} (hm : Odd m) :
    a002129 (2 ^ a * m) = (3 - (2 : ℤ) ^ (a + 1)) * ∑ d ∈ m.divisors, (d : ℤ) := by
  refine a002129_two_pow_mul_of_not_dvd a ?_
  rcases hm with ⟨k, rfl⟩
  omega

theorem three_pow_mod_two (i : ℕ) : (3 ^ i) % 2 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih]

theorem a002129_three_pow_mul_of_not_dvd (b : ℕ) {m : ℕ} (hm : ¬ 3 ∣ m) :
    a002129 (3 ^ b * m) = (∑ i ∈ Finset.range (b + 1), (3 : ℤ) ^ i) * a002129 m := by
  rw [a002129, a002129, sum_divisors_prime_pow_mul Nat.prime_three b hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpar : (3 ^ i * v) % 2 = v % 2 := by
    rw [Nat.mul_mod, three_pow_mod_two, one_mul, Nat.mod_mod]
  rw [hpar]
  split_ifs <;> (push_cast; ring)

theorem two_mul_sum_three_pow (b : ℕ) :
    2 * ∑ i ∈ Finset.range (b + 1), (3 : ℤ) ^ i = (3 : ℤ) ^ (b + 1) - 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem two_mul_a002129_three_pow_mul_of_not_dvd (b : ℕ) {m : ℕ} (hm : ¬ 3 ∣ m) :
    2 * a002129 (3 ^ b * m) = ((3 : ℤ) ^ (b + 1) - 1) * a002129 m := by
  rw [a002129_three_pow_mul_of_not_dvd b hm, ← mul_assoc, two_mul_sum_three_pow]

theorem sum_two_pow_hannaEulerExp (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1),
      ((2 : ℤ) ^ i * (if i = 0 then (2 : ℤ) else 3 * (1 - (2 : ℤ) ^ i))) =
      (3 - (2 : ℤ) ^ (a + 1)) * (2 * (2 : ℤ) ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_right (Nat.succ_ne_zero a)]
    ring

theorem isHannaA161800Series_eulerProductSeries :
    IsHannaA161800Series (eulerProductSeries hannaEulerExp) := by
  refine (isIntExpOfLogCoeffs_int_iff hannaLogCoeff (eulerProductSeries hannaEulerExp)).mpr
    ⟨constantCoeff_eulerProductSeries _, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let a := n.factorization 2
  let m := ordCompl[2] n
  have hnm : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
  rw [unitLogDerivCoeff_eulerProductSeries hannaEulerExp hn, hannaLogCoeff, ← hnm,
    a002129_two_pow_mul_of_not_dvd a hm2, a006519,
    factorization_prime_pow_mul_of_not_dvd Nat.prime_two a hm2,
    sum_divisors_prime_pow_mul Nat.prime_two a hm2]
  have hsum_eq : ∑ v ∈ m.divisors, ∑ i ∈ Finset.range (a + 1),
      ((2 ^ i * v : ℕ) : ℤ) * hannaEulerExp (2 ^ i * v) =
      (∑ i ∈ Finset.range (a + 1),
        ((2 : ℤ) ^ i * (if i = 0 then (2 : ℤ) else 3 * (1 - (2 : ℤ) ^ i)))) *
        ∑ v ∈ m.divisors, (v : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Nat.mem_divisors] at hv
    have hv2 : ¬ 2 ∣ v := fun hd => hm2 (dvd_trans hd hv.1)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hannaEulerExp, factorization_prime_pow_mul_of_not_dvd Nat.prime_two i hv2]
    push_cast
    ring
  rw [hsum_eq, sum_two_pow_hannaEulerExp]
  push_cast
  ring

/-- 1. Existence and single-valuedness of `A(q) ∈ ℤ⟦q⟧` solving OEIS A161800. -/
theorem hanna_series_exists_unique :
    ∃! A : PowerSeries ℤ, IsHannaA161800Series A :=
  existsUnique_of_isIntExpOfLogCoeffs isHannaA161800Series_eulerProductSeries

theorem isHannaA161800Series_hannaSeries : IsHannaA161800Series hannaSeries :=
  Classical.epsilon_spec hanna_series_exists_unique.exists

theorem hannaSeries_eq_eulerProductSeries : hannaSeries = eulerProductSeries hannaEulerExp :=
  hanna_series_exists_unique.unique
    isHannaA161800Series_hannaSeries isHannaA161800Series_eulerProductSeries

/-- Infinite Euler product for `hannaSeries` (`OEIS A161800`). -/
theorem hasProd_hannaSeries :
    HasProd (fun k : ℕ => eulerFactor (k + 1) (hannaEulerExp (k + 1))) hannaSeries := by
  rw [hannaSeries_eq_eulerProductSeries]
  exact hasProd_eulerFactor_eulerProductSeries hannaEulerExp

@[simp]
theorem constantCoeff_hannaSeries : PowerSeries.constantCoeff hannaSeries = 1 :=
  constantCoeff_of_hasProd_eulerFactor hasProd_hannaSeries

theorem unitLogDerivCoeff_hannaSeries {n : ℕ} (hn : 1 ≤ n) :
    unitLogDerivCoeff hannaSeries n = hannaLogCoeff n :=
  ((isIntExpOfLogCoeffs_int_iff hannaLogCoeff hannaSeries).mp isHannaA161800Series_hannaSeries).2
    n hn

/-- Common 4-section polynomial-product factor `F(X) = ∏_{k ≥ 1} (1 - X^k)^(4(3 · 2^(v_2(k)) - 1))`. -/
noncomputable def commonFactorFSeries : PowerSeries ℤ :=
  eulerProductSeries (fun k => -(commonFactorFExp k : ℤ))

@[simp]
theorem constantCoeff_commonFactorFSeries :
    PowerSeries.constantCoeff commonFactorFSeries = 1 :=
  constantCoeff_eulerProductSeries _

/-- Infinite Euler product for `F` (`commonFactorFExp`). -/
theorem hasProd_commonFactorFSeries :
    HasProd
      (fun k : ℕ => (1 - PowerSeries.X ^ (k + 1) : PowerSeries ℤ) ^ commonFactorFExp (k + 1))
      commonFactorFSeries := by
  simp_rw [one_sub_X_pow_pow_eq_eulerFactor]
  exact hasProd_eulerFactor_eulerProductSeries _

theorem natCast_commonFactorFExp (k : ℕ) :
    (commonFactorFExp k : ℤ) = 4 * (3 * (2 : ℤ) ^ (k.factorization 2) - 1) := by
  rw [commonFactorFExp]
  have hge : 1 ≤ 3 * 2 ^ (k.factorization 2) := by
    have hp : 1 ≤ 2 ^ (k.factorization 2) := Nat.one_le_pow _ 2 (by decide)
    omega
  rw [Nat.cast_mul, Nat.cast_sub hge]
  push_cast
  rfl

theorem sum_two_pow_commonFactorFExp (b : ℕ) :
    ∑ i ∈ Finset.range (b + 1), (2 : ℤ) ^ i * (-(4 * (3 * (2 : ℤ) ^ i - 1))) =
      -8 * (2 : ℤ) ^ b * ((2 : ℤ) ^ (b + 1) - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem unitLogDerivCoeff_commonFactorFSeries_two_pow_mul (b : ℕ) {m : ℕ} (hm : ¬ 2 ∣ m) :
    unitLogDerivCoeff commonFactorFSeries (2 ^ b * m) =
      -8 * (2 : ℤ) ^ b * ((2 : ℤ) ^ (b + 1) - 1) * ∑ d ∈ m.divisors, (d : ℤ) := by
  have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero 2)
  have hpos : 1 ≤ 2 ^ b * m := Nat.mul_pos (pow_pos (by decide) b) (Nat.pos_of_ne_zero hm0)
  rw [commonFactorFSeries, unitLogDerivCoeff_eulerProductSeries _ hpos,
    sum_divisors_prime_pow_mul Nat.prime_two b hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Nat.mem_divisors] at hv
  have hv2 : ¬ 2 ∣ v := fun hd => hm (dvd_trans hd hv.1)
  rw [← sum_two_pow_commonFactorFExp b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [natCast_commonFactorFExp, factorization_prime_pow_mul_of_not_dvd Nat.prime_two i hv2]
  push_cast
  ring

theorem sum_divisors_two_pow_mul_of_not_dvd (c : ℕ) {m : ℕ} (hm : ¬ 2 ∣ m) :
    ∑ d ∈ (2 ^ c * m).divisors, (d : ℤ) =
      ((2 : ℤ) ^ (c + 1) - 1) * ∑ d ∈ m.divisors, (d : ℤ) := by
  have hgeom : ∑ i ∈ Finset.range (c + 1), (2 : ℤ) ^ i = (2 : ℤ) ^ (c + 1) - 1 := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [sum_divisors_prime_pow_mul Nat.prime_two c hm, ← hgeom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem four_mul_unitLogDerivCoeff_commonFactorFSeries {k : ℕ} (hk : 1 ≤ k) :
    4 * unitLogDerivCoeff commonFactorFSeries k =
      hannaLogCoeff (4 * k) -
        (2 * (∑ d ∈ (4 * k).divisors, (d : ℤ)) -
          10 * (∑ d ∈ (2 * k).divisors, (d : ℤ)) +
          8 * (∑ d ∈ k.divisors, (d : ℤ))) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  let b := k.factorization 2
  let m := ordCompl[2] k
  have hkm : 2 ^ b * m = k := Nat.ordProj_mul_ordCompl_eq_self k 2
  have hm2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hk0
  have h4k : 4 * k = 2 ^ (b + 2) * m := by rw [← hkm]; ring
  have h2k : 2 * k = 2 ^ (b + 1) * m := by rw [← hkm]; ring
  rw [h4k, h2k, ← hkm, unitLogDerivCoeff_commonFactorFSeries_two_pow_mul b hm2,
    hannaLogCoeff, a002129_two_pow_mul_of_not_dvd (b + 2) hm2, a006519,
    factorization_prime_pow_mul_of_not_dvd Nat.prime_two (b + 2) hm2,
    sum_divisors_two_pow_mul_of_not_dvd (b + 2) hm2,
    sum_divisors_two_pow_mul_of_not_dvd (b + 1) hm2,
    sum_divisors_two_pow_mul_of_not_dvd b hm2]
  push_cast
  ring

/-- Euler-product exponent `(-1)^(k - 1) * 4 * (3^(v_3(k) + 1) - 1)` of `M_3(X)`. -/
def commonFactorM3Exp (k : ℕ) : ℤ :=
  (if k % 2 = 1 then (1 : ℤ) else -1) * (4 * ((3 : ℤ) ^ (k.factorization 3 + 1) - 1))

/-- Common 3-section factor `M_3(X)` in `hannaA161804Series = M_3(q^3) * ψ(q)^3`. -/
noncomputable def commonFactorM3Series : PowerSeries ℤ :=
  eulerProductSeries commonFactorM3Exp

@[simp]
theorem constantCoeff_commonFactorM3Series :
    PowerSeries.constantCoeff commonFactorM3Series = 1 :=
  constantCoeff_eulerProductSeries _

/-- Infinite Euler product for `M_3` (`hannaA161804Series` factor). -/
theorem hasProd_commonFactorM3Series :
    HasProd
      (fun k : ℕ =>
        eulerFactor (k + 1)
          ((if (k + 1) % 2 = 1 then (1 : ℤ) else -1) *
            (4 * ((3 : ℤ) ^ ((k + 1).factorization 3 + 1) - 1))))
      commonFactorM3Series :=
  hasProd_eulerFactor_eulerProductSeries commonFactorM3Exp

theorem sum_three_pow_commonFactorM3Exp (b : ℕ) :
    ∑ i ∈ Finset.range (b + 1), (3 : ℤ) ^ i * (4 * ((3 : ℤ) ^ (i + 1) - 1)) =
      (∑ i ∈ Finset.range (b + 2), (3 : ℤ) ^ i) * ((3 : ℤ) ^ (b + 1) - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h2 := two_mul_sum_three_pow (b + 1)
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun i => (3 : ℤ) ^ i) (b + 2)]
    linear_combination -(3 : ℤ) ^ (b + 1) * h2

theorem three_mul_unitLogDerivCoeff_commonFactorM3Series {k : ℕ} (hk : 1 ≤ k) :
    3 * unitLogDerivCoeff commonFactorM3Series k =
      a002129 (3 * k) * (3 * (a038500 (3 * k) : ℤ)) - 3 * a002129 (3 * k) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  let b := k.factorization 3
  let m := ordCompl[3] k
  have hkm : 3 ^ b * m = k := Nat.ordProj_mul_ordCompl_eq_self k 3
  have hm3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hk0
  have h3k : 3 * k = 3 ^ (b + 1) * m := by rw [← hkm]; ring
  have hMlog : unitLogDerivCoeff commonFactorM3Series (3 ^ b * m) =
      ((∑ i ∈ Finset.range (b + 2), (3 : ℤ) ^ i) * ((3 : ℤ) ^ (b + 1) - 1)) * a002129 m := by
    rw [commonFactorM3Series, unitLogDerivCoeff_eulerProductSeries _ (hkm ▸ hk),
      sum_divisors_prime_pow_mul Nat.prime_three b hm3, a002129, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Nat.mem_divisors] at hv
    have hv3 : ¬ 3 ∣ v := fun hd => hm3 (dvd_trans hd hv.1)
    rw [← sum_three_pow_commonFactorM3Exp b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpar : (3 ^ i * v) % 2 = v % 2 := by
      rw [Nat.mul_mod, three_pow_mod_two, one_mul, Nat.mod_mod]
    rw [commonFactorM3Exp, hpar, factorization_prime_pow_mul_of_not_dvd Nat.prime_three i hv3]
    split_ifs <;> (push_cast; ring)
  rw [h3k, ← hkm, hMlog, a002129_three_pow_mul_of_not_dvd (b + 1) hm3, a038500,
    factorization_prime_pow_mul_of_not_dvd Nat.prime_three (b + 1) hm3]
  push_cast
  ring

theorem isHannaA161804Series_iff (A : PowerSeries ℤ) :
    IsHannaA161804Series A ↔
      PowerSeries.constantCoeff A = 1 ∧
        ∀ n ≥ 1, unitLogDerivCoeff A n = a002129 n * (3 * (a038500 n : ℤ)) := by
  rw [IsHannaA161804Series]
  refine isIntExpOfLogCoeffs_iff_of_eq_intCast
    (fun n => a002129 n * (3 * (a038500 n : ℤ))) (fun n _ => ?_) A
  push_cast
  rfl

theorem hanna_a161804_series_exists_unique :
    ∃! A : PowerSeries ℤ, IsHannaA161804Series A := by
  let ePsi : ℕ → ℤ := fun d => if d % 2 = 1 then (1 : ℤ) else -1
  let P₀ := eulerProductSeries ePsi
  have hP₀_const : PowerSeries.constantCoeff P₀ = 1 := constantCoeff_eulerProductSeries ePsi
  have hP₀_log : ∀ n ≥ 1, unitLogDerivCoeff P₀ n = a002129 n := by
    intro n hn
    rw [unitLogDerivCoeff_eulerProductSeries ePsi hn, a002129_eq_sum_divisors]
  have huniv := universal_p_adic_hanna_transform 3 Nat.prime_three P₀ hP₀_const
  rcases huniv with ⟨H₀, ⟨hH₀_exp, _⟩, _⟩
  have hlog_eq :
      ratLogSeries (fun n => (unitLogDerivCoeff P₀ n * ((3 : ℤ) ^ (n.factorization 3 + 1)) : ℚ)) =
      ratLogSeries (fun n => (a002129 n * (3 * (a038500 n : ℤ)) : ℚ)) := by
    refine ratLogSeries_congr fun n hn => ?_
    rw [hP₀_log n hn]
    simp [a038500, pow_succ']
  have hH₀_161804 : IsHannaA161804Series H₀ := by
    rwa [IsHannaA161804Series, IsIntExpOfLogCoeffs, ← hlog_eq]
  exact existsUnique_of_isIntExpOfLogCoeffs hH₀_161804

theorem isHannaA161804Series_hannaA161804Series : IsHannaA161804Series hannaA161804Series :=
  Classical.epsilon_spec hanna_a161804_series_exists_unique.exists

@[simp]
theorem constantCoeff_hannaA161804Series : PowerSeries.constantCoeff hannaA161804Series = 1 :=
  ((isHannaA161804Series_iff hannaA161804Series).mp isHannaA161804Series_hannaA161804Series).1

theorem unitLogDerivCoeff_hannaA161804Series {n : ℕ} (hn : 1 ≤ n) :
    unitLogDerivCoeff hannaA161804Series n = a002129 n * (3 * (a038500 n : ℤ)) :=
  ((isHannaA161804Series_iff hannaA161804Series).mp isHannaA161804Series_hannaA161804Series).2 n hn

theorem hannaA161804Series_eq_expand_mul_of_unitLogDerivCoeff {P : PowerSeries ℤ}
    (hP0 : PowerSeries.constantCoeff P = 1)
    (hPlog : ∀ n ≥ 1, unitLogDerivCoeff P n = a002129 n) :
    hannaA161804Series =
      PowerSeries.expand 3 (Nat.succ_ne_zero 2) commonFactorM3Series * P ^ 3 := by
  let R_rhs := PowerSeries.expand 3 (Nat.succ_ne_zero 2) commonFactorM3Series * P ^ 3
  have hexp0 : PowerSeries.constantCoeff
      (PowerSeries.expand 3 (Nat.succ_ne_zero 2) commonFactorM3Series) = 1 := by
    rw [PowerSeries.constantCoeff_expand, constantCoeff_commonFactorM3Series]
  have hP3_0 : PowerSeries.constantCoeff (P ^ 3) = 1 := by simp [hP0]
  have hR0 : PowerSeries.constantCoeff R_rhs = 1 := by simp [R_rhs, hexp0, hP3_0]
  have hR_spec : IsHannaA161804Series R_rhs := by
    rw [isHannaA161804Series_iff]
    refine ⟨hR0, fun n hn => ?_⟩
    rw [← unitLogDerivCoeffR_int, unitLogDerivCoeffR_mul hexp0 hP3_0,
      unitLogDerivCoeffR_pow hP0, unitLogDerivCoeffR_int P n, hPlog n hn]
    by_cases hn3 : 3 ∣ n
    · obtain ⟨k, rfl⟩ := hn3
      have hk1 : 1 ≤ k := by omega
      rw [unitLogDerivCoeffR_expand_mul (Nat.succ_ne_zero 2) constantCoeff_commonFactorM3Series k,
        unitLogDerivCoeffR_int]
      have hM := three_mul_unitLogDerivCoeff_commonFactorM3Series hk1
      push_cast
      linear_combination hM
    · rw [unitLogDerivCoeffR_expand_of_not_dvd (Nat.succ_ne_zero 2)
        constantCoeff_commonFactorM3Series hn3, zero_add, a038500,
        Nat.factorization_eq_zero_of_not_dvd hn3]
      norm_num
      ring
  exact hanna_a161804_series_exists_unique.unique
    isHannaA161804Series_hannaA161804Series hR_spec

/-- 8. Parametric 2-Adic Integrality Criterion (matching `Challenge.lean` Theorem 8). -/
theorem hanna_parametric_2adic_integrality_iff (c : ℕ → ℤ) :
    (∃ A : PowerSeries ℤ,
      IsParam2AdicExp (fun a => (c a : ℚ)) (toRatPowerSeries A)) ↔
      ∀ a : ℕ, 1 ≤ a →
        ((2 : ℤ) ^ a) ∣
          ((3 - (2 : ℤ) ^ (a + 1)) * c a - (3 - (2 : ℤ) ^ a) * c (a - 1)) := by
  have hparam_iff : ∀ A : PowerSeries ℤ,
      IsParam2AdicExp (fun a => (c a : ℚ)) (toRatPowerSeries A) ↔
        PowerSeries.constantCoeff A = 1 ∧
          ∀ n ≥ 1, unitLogDerivCoeff A n = a002129 n * c (n.factorization 2) := by
    intro A
    rw [IsParam2AdicExp]
    refine isIntExpOfLogCoeffs_iff_of_eq_intCast
      (fun n => a002129 n * c (n.factorization 2)) (fun n _ => ?_) A
    push_cast
    rfl
  constructor
  · rintro ⟨A, hA⟩
    rcases (hparam_iff A).mp hA with ⟨hA0, hAlog⟩
    let b := eulerExtractExp A
    have hAb : HasProd (fun k => eulerFactor (k + 1) (b (k + 1))) A :=
      hasProd_eulerExtractExp A hA0
    have hpow_eval : ∀ a : ℕ,
        ∑ j ∈ Finset.range (a + 1), (2 : ℤ) ^ j * b (2 ^ j) =
          (3 - (2 : ℤ) ^ (a + 1)) * c a := by
      intro a
      have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      have hdiv := unitLogDerivCoeff_of_hasProd_eulerFactor (e := b) hAb hpos
      rw [hAlog (2 ^ a) hpos, Nat.factorization_pow_self Nat.prime_two] at hdiv
      have ha2129 : a002129 (2 ^ a) = 3 - (2 : ℤ) ^ (a + 1) := by
        simpa using a002129_two_pow_mul_of_not_dvd a (by decide : ¬ 2 ∣ 1)
      rw [ha2129] at hdiv
      rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map] at hdiv
      simpa only [Function.Embedding.coeFn_mk, Nat.cast_pow, Nat.cast_ofNat] using hdiv.symm
    intro a ha
    have ha_eq : (a - 1) + 1 = a := Nat.sub_add_cancel ha
    have hstep := hpow_eval ((a - 1) + 1)
    rw [Finset.sum_range_succ, hpow_eval (a - 1), ha_eq] at hstep
    exact ⟨b (2 ^ a), by linear_combination -hstep⟩
  · intro hdvd
    let fval : ℕ → ℤ := fun a => (3 - (2 : ℤ) ^ (a + 1)) * c a
    let e₂ : ℕ → ℤ
      | 0 => c 0
      | j + 1 => (fval (j + 1) - fval j) / ((2 : ℤ) ^ (j + 1))
    have he₂_sum : ∀ a : ℕ,
        ∑ j ∈ Finset.range (a + 1), (2 : ℤ) ^ j * e₂ j = fval a := by
      intro a
      induction a with
      | zero =>
        simp [e₂, fval]
      | succ a ih =>
        have hdiv_a : ((2 : ℤ) ^ (a + 1)) ∣ (fval (a + 1) - fval a) := by
          simpa [fval] using hdvd (a + 1) (Nat.succ_pos a)
        have hmul_a : ((2 : ℤ) ^ (a + 1)) * e₂ (a + 1) = fval (a + 1) - fval a :=
          Int.mul_ediv_cancel' hdiv_a
        rw [Finset.sum_range_succ, ih, hmul_a]
        ring
    let expFn : ℕ → ℤ := fun k => e₂ (k.factorization 2)
    let A := eulerProductSeries expFn
    refine ⟨A, (hparam_iff A).mpr ⟨constantCoeff_eulerProductSeries expFn, ?_⟩⟩
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    let a := n.factorization 2
    let m := ordCompl[2] n
    have hnm : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
    have hm2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
    rw [unitLogDerivCoeff_eulerProductSeries expFn hn, ← hnm,
      a002129_two_pow_mul_of_not_dvd a hm2,
      factorization_prime_pow_mul_of_not_dvd Nat.prime_two a hm2,
      sum_divisors_prime_pow_mul Nat.prime_two a hm2]
    have hinner : ∑ v ∈ m.divisors, ∑ j ∈ Finset.range (a + 1),
        ((2 ^ j * v : ℕ) : ℤ) * expFn (2 ^ j * v) =
        (∑ j ∈ Finset.range (a + 1), (2 : ℤ) ^ j * e₂ j) * ∑ v ∈ m.divisors, (v : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Nat.mem_divisors] at hv
      have hv2 : ¬ 2 ∣ v := fun hd => hm2 (dvd_trans hd hv.1)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [expFn]
      rw [factorization_prime_pow_mul_of_not_dvd Nat.prime_two j hv2]
      ring
    rw [hinner, he₂_sum a]
    dsimp only [fval]
    ring

end OeisA161800
