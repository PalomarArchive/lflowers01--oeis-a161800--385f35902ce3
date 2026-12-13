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
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Theta Series, Bilateral Rothe Products, Cubic `ψ`-Norm & Logarithmic Derivatives

This module develops the formal `q`-series infrastructure in `ℤ⟦X⟧` supporting the resolution of
Paul D. Hanna's `p`-adic divisor-exponential cluster (`OEIS A161800`–`A161804`):

1. Oblong-exponent casting (`natCast_oblongExp`), `Multipliable` / `HasProd` / unit
   (`constantCoeff = 1`) properties of `qPochhammerInf step` (`1 ≤ step`), `PowerSeries.expand`
   scaling, and `evalNegHom` product identities.
2. Existence, uniqueness (`∃!`), and `Classical.epsilon` specification lemmas for `theta3Series`,
   `theta2NormSeries`, `psiSeries`, `squaresSeries`, and the bilateral pentagonal sum `A0Series`,
   together with their modulo-2, modulo-4, and modulo-3 parity/trisection decompositions proved by
   splitting summation indices.
3. A Laurent-free unified `(p, s)` bilateral specialization of Rothe's finite `q`-binomial theorem
   establishing the `qPochhammerInf` product identities for `psiSeries`, `theta3Series`, and
   `A0Series`.
4. An `EisensteinInt` (`ℤ × ℤ` with `ω^2 = -1 - ω`) `PowerSeries.rescale` norm derivation of
   Ramanujan's cubic `ψ`-norm identity
   `(A0Series ^ 3 + X * expand 3 _ psiSeries ^ 3) * expand 3 _ psiSeries = psiSeries ^ 4`.
5. Formal `eulerTheta` logarithmic-derivative formulas `unitLogDerivCoeff psiSeries n = a002129 n`
   and `unitLogDerivCoeff theta3Series n` (`= 2 * a002129 n` for odd `n`, `= 4 * a002129 n` for
   `n % 4 = 2`).

*Classical and formalization credits:* Infinite-product generating functions and divisor-sum
logarithmic derivatives are due to Euler (1748, Cap. XVI, pp. 253-275; E175, 1751),
the finite `q`-binomial product expansion to Rothe (*Systematisches Lehrbuch
der Arithmetik*, 1811, Zweyter Theil, Vorrede, pp. xxix-xxx), theta
triple-product specializations to Jacobi (*Fundamenta Nova*, 1829, Secs. 64-66, pp. 180-188),
and `φ`/`ψ` dissections and cubic AGM identities to Ramanujan (see Berndt, *Ramanujan's
Notebooks*, Part III, 1991, Ch. 16, Entries 22, 25, and 31, pp. 36-37, 40, 48-51; Ch. 20, Entry 1,
pp. 345-350, and Fine, *Basic Hypergeometric Series and Applications*, 1988, Sec. 34, Eq. 34.3,
p. 84). External proof-assistant formalizations cover analytic Jacobi theta functions and triple-product
specializations (`Mathlib/NumberTheory/ModularForms/JacobiTheta/`, `facebookresearch/atlas-lean`,
`raghavs1729/Research-Math`, and Isabelle AFP `Theta_Functions`), analytic Lambert-series and
divisor-sum identities (Isabelle AFP `Lambert_Series`, Eberl 2023; release `2026-10-26`), and
Jacobi's `(q; q)_∞^3` Euler-product cube identity (`AxiomMath/RogersRamanujan`,
`google-deepmind/formal-papers`, `primaryhosting/brockian-mathematics`,
`yuma-mizuno/KR-mod9-lean`, and `tomdif/RamanujanLean`), which is distinct from Ramanujan's cubic
`ψ`-norm identity `(A_0(X)^3 + X ψ(X^3)^3) ψ(X^3) = ψ(X)^4` formalized below (`cubic_psi_norm`);
this module provides a standalone `PowerSeries ℤ` development in Mathlib `v4.36.0` with no
mathematical or formalization priority claimed for these classical identities.
-/

@[expose] public section

namespace OeisA161800

open Filter
open scoped PowerSeries.WithPiTopology Topology

/-! ### 1. Oblong Exponents and `qPochhammerInf` Product Infrastructure -/

theorem natCast_oblongExp (m : ℤ) : (oblongExp m : ℤ) = m * (m + 1) := by
  rcases le_or_gt 0 m with hm | hm
  · exact Int.toNat_of_nonneg (mul_nonneg hm (by omega))
  · exact Int.toNat_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))

@[simp]
theorem oblongExp_natCast (n : ℕ) : oblongExp (n : ℤ) = n * (n + 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [natCast_oblongExp]
  push_cast
  ring

@[simp]
theorem oblongExp_neg_succ (n : ℕ) : oblongExp (-(n : ℤ) - 1) = n * (n + 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [natCast_oblongExp]
  push_cast
  ring

theorem hasProd_qPochhammerInf_expand {step : ℕ} (hstep : step ≠ 0) :
    HasProd
      (fun k : ℕ => (1 - PowerSeries.X ^ (step * (k + 1)) : PowerSeries ℤ))
      (PowerSeries.expand step hstep (PowerSeries.pentagonalSeries ℤ)) := by
  have hbase := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ] at hbase ⊢
  intro d
  have hprod : ∀ s : Finset ℕ,
      (∏ k ∈ s, (1 - PowerSeries.X ^ (step * (k + 1)) : PowerSeries ℤ)) =
        PowerSeries.expand step hstep
          (∏ k ∈ s, (1 - PowerSeries.X ^ (k + 1) : PowerSeries ℤ)) := by
    intro s
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  simp_rw [hprod, PowerSeries.coeff_expand step hstep]
  by_cases hdvd : step ∣ d
  · simpa [ite_eq_left hdvd] using hbase (d / step)
  · simp_rw [ite_eq_right hdvd]
    exact tendsto_const_nhds

theorem multipliable_qPochhammerInf {step : ℕ} (hstep : 1 ≤ step) :
    Multipliable (fun k : ℕ => (1 - PowerSeries.X ^ (step * (k + 1)) : PowerSeries ℤ)) :=
  (hasProd_qPochhammerInf_expand (by omega : step ≠ 0)).multipliable

theorem qPochhammerInf_eq_expand_pentagonalSeries {step : ℕ} (hstep : step ≠ 0) :
    qPochhammerInf step = PowerSeries.expand step hstep (PowerSeries.pentagonalSeries ℤ) :=
  (hasProd_qPochhammerInf_expand hstep).tprod_eq

theorem hasProd_qPochhammerInf {step : ℕ} (hstep : 1 ≤ step) :
    HasProd
      (fun k : ℕ => (1 - PowerSeries.X ^ (step * (k + 1)) : PowerSeries ℤ))
      (qPochhammerInf step) := by
  have hne : step ≠ 0 := by omega
  rw [qPochhammerInf_eq_expand_pentagonalSeries hne]
  exact hasProd_qPochhammerInf_expand hne

@[simp]
theorem constantCoeff_pentagonalSeries_int :
    PowerSeries.constantCoeff (PowerSeries.pentagonalSeries ℤ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h0 : pentagonal 0 = 0 := by simp [pentagonal_def]
  rw [← h0, PowerSeries.coeff_pentagonalSeries_pentagonal]
  rfl

theorem constantCoeff_qPochhammerInf {step : ℕ} (hstep : 1 ≤ step) :
    PowerSeries.constantCoeff (qPochhammerInf step) = 1 := by
  have hne : step ≠ 0 := by omega
  rw [qPochhammerInf_eq_expand_pentagonalSeries hne, PowerSeries.constantCoeff_expand,
    constantCoeff_pentagonalSeries_int]

theorem isUnit_qPochhammerInf {step : ℕ} (hstep : 1 ≤ step) :
    IsUnit (qPochhammerInf step) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qPochhammerInf hstep]
  exact isUnit_one

theorem qPochhammerInf_ne_zero {step : ℕ} (hstep : 1 ≤ step) :
    qPochhammerInf step ≠ 0 := by
  intro h0
  have hc := constantCoeff_qPochhammerInf hstep
  rw [h0, map_zero] at hc
  exact zero_ne_one hc

theorem expand_qPochhammerInf {m step : ℕ} (hm : m ≠ 0) (hstep : 1 ≤ step) :
    PowerSeries.expand m hm (qPochhammerInf step) = qPochhammerInf (m * step) := by
  have hs : step ≠ 0 := by omega
  rw [qPochhammerInf_eq_expand_pentagonalSeries hs,
    qPochhammerInf_eq_expand_pentagonalSeries (Nat.mul_ne_zero hm hs),
    PowerSeries.expand_mul m hm step hs]

theorem expand_injective {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0) :
    Function.Injective (PowerSeries.expand p hp : PowerSeries R → PowerSeries R) := by
  intro f g hfg
  ext m
  have hm := congrArg (PowerSeries.coeff (p * m)) hfg
  simpa [PowerSeries.coeff_expand_mul p hp] using hm

theorem evalNegHom_expand_even {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0) (f : PowerSeries R) :
    PowerSeries.evalNegHom (PowerSeries.expand (2 * m) (Nat.mul_ne_zero (Nat.succ_ne_zero 1) hm) f) =
      PowerSeries.expand (2 * m) (Nat.mul_ne_zero (Nat.succ_ne_zero 1) hm) f := by
  set p := 2 * m
  have hp : p ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero 1) hm
  ext n
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_expand p hp]
  by_cases hdvd : p ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : (-1 : R) ^ (p * k) = 1 := by
      show (-1 : R) ^ (2 * m * k) = 1
      rw [show 2 * m * k = 2 * (m * k) by ring, pow_mul]
      simp
    rw [ite_eq_left ⟨k, rfl⟩, h1, one_mul]
  · rw [ite_eq_right hdvd, mul_zero]

theorem evalNegHom_expand_odd {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0) (hodd : p % 2 = 1)
    (f : PowerSeries R) :
    PowerSeries.evalNegHom (PowerSeries.expand p hp f) =
      PowerSeries.expand p hp (PowerSeries.evalNegHom f) := by
  unfold PowerSeries.evalNegHom
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand p hp, PowerSeries.coeff_expand p hp]
  by_cases hdvd : p ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left ⟨k, rfl⟩,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), PowerSeries.coeff_rescale]
    have hp1 : (-1 : R) ^ p = -1 := by
      have hdiv : p = 2 * (p / 2) + 1 := by omega
      rw [hdiv, pow_add, pow_mul]
      simp
    rw [pow_mul, hp1]
  · rw [ite_eq_right hdvd, ite_eq_right hdvd, mul_zero]

theorem evalNegHom_qPochhammerInf_even {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.evalNegHom (qPochhammerInf (2 * m)) = qPochhammerInf (2 * m) := by
  have hm0 : m ≠ 0 := by omega
  have h2m : 2 * m ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero 1) hm0
  rw [qPochhammerInf_eq_expand_pentagonalSeries h2m]
  exact evalNegHom_expand_even m hm0 _

/-! ### 2. Finite `qFact` Helpers and `evalNegHom` Product Identities -/

namespace Theta3Aux

def qBinom {A : Type*} [CommRing A] (q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, j + 1 => qBinom q m j + q ^ (j + 1) * qBinom q m (j + 1)

def qFact {A : Type*} [CommRing A] (q : A) (n : ℕ) : A :=
  ∏ k ∈ Finset.range n, (1 - q ^ (k + 1))

@[simp]
theorem qFact_zero {A : Type*} [CommRing A] (q : A) : qFact q 0 = 1 := rfl

theorem qFact_succ {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    qFact q (n + 1) = qFact q n * (1 - q ^ (n + 1)) :=
  Finset.prod_range_succ _ n

theorem expand_qFact {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0) (M : ℕ) :
    PowerSeries.expand p hp (qFact (PowerSeries.X : PowerSeries R) M) =
      qFact ((PowerSeries.X : PowerSeries R) ^ p) M := by
  simp only [qFact, map_prod, map_sub, map_one, map_pow, PowerSeries.expand_X]

theorem coeff_qFact_X_eq_pentagonalSeries {R : Type*} [CommRing R] {M i : ℕ} (hi : i < M) :
    (qFact (PowerSeries.X : PowerSeries R) M).coeff i =
      (PowerSeries.pentagonalSeries R).coeff i := by
  nontriviality R
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R i)
  set K := max M (s.sup id + 1)
  have hsK : s ⊆ Finset.range K := by
    intro x hx
    rw [Finset.mem_range]
    have hxsup : x ≤ s.sup id := Finset.le_sup (f := id) hx
    omega
  have hMK : M ≤ K := le_max_left _ _
  have hK : (qFact (PowerSeries.X : PowerSeries R) K).coeff i =
      (PowerSeries.pentagonalSeries R).coeff i := hs (Finset.range K) hsK
  have hsplitK : qFact (PowerSeries.X : PowerSeries R) K =
      qFact (PowerSeries.X : PowerSeries R) M *
        ∏ k ∈ Finset.Ico M K, (1 - (PowerSeries.X : PowerSeries R) ^ (k + 1)) :=
    (Finset.prod_range_mul_prod_Ico _ hMK).symm
  rw [← hK, hsplitK]
  symm
  refine PowerSeries.coeff_mul_prod_one_sub_of_lt_order i (Finset.Ico M K)
    (qFact (PowerSeries.X : PowerSeries R) M)
    (fun k => (PowerSeries.X : PowerSeries R) ^ (k + 1)) fun k hk => ?_
  rw [PowerSeries.order_X_pow]
  have hMk : M ≤ k := (Finset.mem_Ico.mp hk).1
  exact_mod_cast (by omega : i < k + 1)

theorem coeff_qFact_X_pow_eq_qPochhammerInf {step M i : ℕ} (hstep : 1 ≤ step) (hi : i < M) :
    (qFact ((PowerSeries.X : PowerSeries ℤ) ^ step) M).coeff i =
      (qPochhammerInf step).coeff i := by
  have hs : step ≠ 0 := by omega
  rw [← expand_qFact step hs M, qPochhammerInf_eq_expand_pentagonalSeries hs,
    PowerSeries.coeff_expand step hs, PowerSeries.coeff_expand step hs]
  split_ifs with hdvd
  · exact coeff_qFact_X_eq_pentagonalSeries (Nat.lt_of_le_of_lt (Nat.div_le_self i step) hi)
  · rfl

theorem coeff_mul_eq_of_coeff_le_eq {R : Type*} [Semiring R] {f₁ f₂ g₁ g₂ : PowerSeries R} {d : ℕ}
    (h₁ : ∀ i ≤ d, f₁.coeff i = g₁.coeff i) (h₂ : ∀ i ≤ d, f₂.coeff i = g₂.coeff i) :
    (f₁ * f₂).coeff d = (g₁ * g₂).coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [h₁ p.1 (by omega), h₂ p.2 (by omega)]

theorem coeff_evalNegHom_eq_of_coeff_le_eq {R : Type*} [CommRing R] {f g : PowerSeries R} {d : ℕ}
    (h : ∀ i ≤ d, f.coeff i = g.coeff i) :
    (PowerSeries.evalNegHom f).coeff d = (PowerSeries.evalNegHom g).coeff d := by
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, h d le_rfl]

theorem prod_range_two_mul {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ k ∈ Finset.range (2 * N), f k =
      ∏ j ∈ Finset.range N, (f (2 * j) * f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ, mul_assoc]

theorem prod_range_three_mul {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ k ∈ Finset.range (3 * N), f k =
      ∏ j ∈ Finset.range N, (f (3 * j) * f (3 * j + 1) * f (3 * j + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 2 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ]
    simp only [mul_assoc]

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), f k =
      ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem sum_range_three_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ k ∈ Finset.range (3 * N), f k =
      ∑ j ∈ Finset.range N, (f (3 * j) + f (3 * j + 1) + f (3 * j + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 2 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    simp only [add_assoc]

end Theta3Aux

theorem evalNegHom_qPochhammerInf_one_mul :
    PowerSeries.evalNegHom (qPochhammerInf 1) * (qPochhammerInf 1 * qPochhammerInf 4) =
      qPochhammerInf 2 ^ 3 := by
  ext d
  set N := d + 1
  have hfin :
      PowerSeries.evalNegHom (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * N)) *
          (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * N) *
            Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) N) =
        Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * N) *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) N ^ 2 := by
    simp only [Theta3Aux.qFact, map_prod, Theta3Aux.prod_range_two_mul, ← Finset.prod_pow]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.evalNegHom_X,
      show 2 * j + 1 + 1 = 2 * j + 2 from rfl]
    have ho : (-(PowerSeries.X : PowerSeries ℤ)) ^ (2 * j + 1) =
        -((PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
    have he : (-(PowerSeries.X : PowerSeries ℤ)) ^ (2 * j + 2) =
        (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 2) := by
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul, neg_sq, ← pow_mul]
    have hp1 : ((PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1)) ^ 2 =
        ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (2 * j + 1) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hp2 : (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 2) =
        ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (j + 1) := by
      rw [← pow_mul, show 2 * j + 2 = 2 * (j + 1) by omega]
    have hp3 : ((PowerSeries.X : PowerSeries ℤ) ^ 4) ^ (j + 1) =
        ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (2 * j + 2) := by
      rw [← pow_mul, ← pow_mul]; congr 1; omega
    rw [ho, he]
    calc
      (1 - -(PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1)) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 2)) *
          ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1)) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 2)) *
            (1 - ((PowerSeries.X : PowerSeries ℤ) ^ 4) ^ (j + 1)))
          = (1 - ((PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1)) ^ 2) *
              (1 - ((PowerSeries.X : PowerSeries ℤ) ^ 4) ^ (j + 1)) *
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 2)) ^ 2 := by ring
      _ = (1 - ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (2 * j + 1)) *
            (1 - ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (2 * j + 2)) *
            (1 - ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (j + 1)) ^ 2 := by
            rw [hp1, hp3, hp2]
  have hc := congrArg (PowerSeries.coeff d) hfin
  have hq1_2N : ∀ i ≤ d,
      (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * N)).coeff i =
        (qPochhammerInf 1).coeff i := by
    intro i hi
    simpa using Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (step := 1) (by omega)
      (by omega : i < 2 * N)
  have hq4_N : ∀ i ≤ d,
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) N).coeff i =
        (qPochhammerInf 4).coeff i := fun i hi =>
    Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega)
  have hq2_2N : ∀ i ≤ d,
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * N)).coeff i =
        (qPochhammerInf 2).coeff i := fun i hi =>
    Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega)
  have hq2_N : ∀ i ≤ d,
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) N).coeff i =
        (qPochhammerInf 2).coeff i := fun i hi =>
    Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega)
  have hlhs :
      (PowerSeries.evalNegHom (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * N)) *
          (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * N) *
            Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) N)).coeff d =
        (PowerSeries.evalNegHom (qPochhammerInf 1) *
          (qPochhammerInf 1 * qPochhammerInf 4)).coeff d :=
    Theta3Aux.coeff_mul_eq_of_coeff_le_eq
      (fun i hi => Theta3Aux.coeff_evalNegHom_eq_of_coeff_le_eq fun j hj => hq1_2N j (by omega))
      (fun i hi => Theta3Aux.coeff_mul_eq_of_coeff_le_eq
        (fun j hj => hq1_2N j (by omega)) (fun j hj => hq4_N j (by omega)))
  have hrhs :
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * N) *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) N ^ 2).coeff d =
        (qPochhammerInf 2 ^ 3).coeff d := by
    rw [pow_two (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) N),
      show qPochhammerInf 2 ^ 3 = qPochhammerInf 2 * (qPochhammerInf 2 * qPochhammerInf 2)
      by ring]
    exact Theta3Aux.coeff_mul_eq_of_coeff_le_eq hq2_2N fun i hi =>
      Theta3Aux.coeff_mul_eq_of_coeff_le_eq
        (fun j hj => hq2_N j (by omega)) (fun j hj => hq2_N j (by omega))
  exact hlhs.symm.trans (hc.trans hrhs)

theorem evalNegHom_qPochhammerInf_odd_mul {step : ℕ} (hstep : 1 ≤ step) (hodd : step % 2 = 1) :
    PowerSeries.evalNegHom (qPochhammerInf step) *
        (qPochhammerInf step * qPochhammerInf (4 * step)) =
      qPochhammerInf (2 * step) ^ 3 := by
  have hs : step ≠ 0 := Nat.ne_of_gt hstep
  have h := congrArg (PowerSeries.expand step hs) evalNegHom_qPochhammerInf_one_mul
  simp only [map_mul, map_pow] at h
  rw [← evalNegHom_expand_odd hs hodd, expand_qPochhammerInf hs (by omega),
    expand_qPochhammerInf hs (by omega), expand_qPochhammerInf hs (by omega),
    Nat.mul_one, Nat.mul_comm step 4, Nat.mul_comm step 2] at h
  exact h

theorem evalNegHom_qPochhammerInf_one :
    PowerSeries.evalNegHom (qPochhammerInf 1) =
      qPochhammerInf 2 ^ 3 *
        PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 4) 1 := by
  have hc : PowerSeries.constantCoeff (qPochhammerInf 1 * qPochhammerInf 4) = (1 : ℤˣ) := by
    rw [map_mul, constantCoeff_qPochhammerInf (by omega), constantCoeff_qPochhammerInf (by omega),
      mul_one]
    rfl
  have hinv := PowerSeries.mul_invOfUnit (qPochhammerInf 1 * qPochhammerInf 4) 1 hc
  calc
    PowerSeries.evalNegHom (qPochhammerInf 1)
        = PowerSeries.evalNegHom (qPochhammerInf 1) *
            ((qPochhammerInf 1 * qPochhammerInf 4) *
              PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 4) 1) := by
          rw [hinv, mul_one]
    _ = (PowerSeries.evalNegHom (qPochhammerInf 1) *
          (qPochhammerInf 1 * qPochhammerInf 4)) *
          PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 4) 1 := by ring
    _ = qPochhammerInf 2 ^ 3 *
          PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 4) 1 := by
          rw [evalNegHom_qPochhammerInf_one_mul]

theorem evalNegHom_qPochhammerInf_three :
    PowerSeries.evalNegHom (qPochhammerInf 3) =
      qPochhammerInf 6 ^ 3 *
        PowerSeries.invOfUnit (qPochhammerInf 3 * qPochhammerInf 12) 1 := by
  have hc : PowerSeries.constantCoeff (qPochhammerInf 3 * qPochhammerInf 12) = (1 : ℤˣ) := by
    rw [map_mul, constantCoeff_qPochhammerInf (by omega), constantCoeff_qPochhammerInf (by omega),
      mul_one]
    rfl
  have hinv := PowerSeries.mul_invOfUnit (qPochhammerInf 3 * qPochhammerInf 12) 1 hc
  have hm := evalNegHom_qPochhammerInf_odd_mul (step := 3) (by omega) rfl
  calc
    PowerSeries.evalNegHom (qPochhammerInf 3)
        = PowerSeries.evalNegHom (qPochhammerInf 3) *
            ((qPochhammerInf 3 * qPochhammerInf 12) *
              PowerSeries.invOfUnit (qPochhammerInf 3 * qPochhammerInf 12) 1) := by
          rw [hinv, mul_one]
    _ = (PowerSeries.evalNegHom (qPochhammerInf 3) *
          (qPochhammerInf 3 * qPochhammerInf 12)) *
          PowerSeries.invOfUnit (qPochhammerInf 3 * qPochhammerInf 12) 1 := by ring
    _ = qPochhammerInf 6 ^ 3 *
          PowerSeries.invOfUnit (qPochhammerInf 3 * qPochhammerInf 12) 1 := by
          simpa using congrArg
            (· * PowerSeries.invOfUnit (qPochhammerInf 3 * qPochhammerInf 12) 1) hm

/-! ### 3. Existence, Uniqueness, Specs & Parity/Trisection Decompositions -/

/-- Bilateral pentagonal series `A_0(q) = ∑_{m ∈ ℤ} q^(m(3m - 1)/2)` appearing in the
trisection `ψ(q) = A_0(q^3) + q ψ(q^9)`. -/
def IsA0Series (A : PowerSeries ℤ) : Prop :=
  HasSum (fun m : ℤ => (PowerSeries.X ^ pentagonal m : PowerSeries ℤ)) A

/-- Canonical bilateral pentagonal series `A_0(q) ∈ ℤ⟦q⟧`. -/
noncomputable def A0Series : PowerSeries ℤ := Classical.epsilon IsA0Series

theorem existsUnique_hasSum_X_pow {ι : Type*} (e : ι → ℕ) (S : ℕ → Finset ι)
    (hS : ∀ i, i ∈ S (e i)) :
    ∃! T : PowerSeries ℤ, HasSum (fun i : ι => (PowerSeries.X ^ e i : PowerSeries ℤ)) T := by
  let g : PowerSeries ℤ := PowerSeries.mk fun d =>
    ∑ i ∈ S d, ((PowerSeries.X ^ e i : PowerSeries ℤ)).coeff d
  have hg : HasSum (fun i : ι => (PowerSeries.X ^ e i : PowerSeries ℤ)) g := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ]
    intro d
    rw [PowerSeries.coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    rw [PowerSeries.coeff_X_pow, ite_eq_right]
    rintro rfl
    exact hi (hS i)
  exact ⟨g, hg, fun T hT => hT.unique hg⟩

theorem coeff_of_hasSum_X_pow {ι : Type*} {e : ι → ℕ} {T : PowerSeries ℤ}
    (hT : HasSum (fun i : ι => (PowerSeries.X ^ e i : PowerSeries ℤ)) T) {d : ℕ}
    (S : Finset ι) (hS : ∀ i, e i ≤ d → i ∈ S) :
    T.coeff d = ∑ i ∈ S, ((PowerSeries.X ^ e i : PowerSeries ℤ)).coeff d := by
  have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hT d
  have hfin : HasSum (fun i : ι => ((PowerSeries.X ^ e i : PowerSeries ℤ)).coeff d)
      (∑ i ∈ S, ((PowerSeries.X ^ e i : PowerSeries ℤ)).coeff d) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    rw [PowerSeries.coeff_X_pow, ite_eq_right]
    rintro rfl
    exact hi (hS i le_rfl)
  exact hd.unique hfin

theorem theta3Series_exists_unique : ∃! T : PowerSeries ℤ, IsTheta3Series T := by
  refine existsUnique_hasSum_X_pow (fun m : ℤ => m.natAbs ^ 2)
    (fun d => Finset.Icc (-(d : ℤ)) (d : ℤ)) fun m => ?_
  rw [Finset.mem_Icc]
  have hle : m.natAbs ≤ m.natAbs ^ 2 := by
    rcases m.natAbs with _ | k <;> [simp; nlinarith]
  omega

theorem isTheta3Series_theta3Series : IsTheta3Series theta3Series :=
  Classical.epsilon_spec theta3Series_exists_unique.exists

theorem eq_theta3Series_of_isTheta3Series {T : PowerSeries ℤ} (hT : IsTheta3Series T) :
    T = theta3Series :=
  hT.unique isTheta3Series_theta3Series

theorem theta2NormSeries_exists_unique : ∃! T : PowerSeries ℤ, IsTheta2NormSeries T := by
  refine existsUnique_hasSum_X_pow oblongExp
    (fun d => Finset.Icc (-((d : ℤ) + 1)) ((d : ℤ) + 1)) fun m => ?_
  rw [Finset.mem_Icc]
  have h := natCast_oblongExp m
  rcases le_or_gt 0 m with hm | hm
  · have h2 : m ≤ m * (m + 1) := by nlinarith
    omega
  · have h2 : -m - 1 ≤ m * (m + 1) := by nlinarith [sq_nonneg (m + 1)]
    omega

theorem isTheta2NormSeries_theta2NormSeries : IsTheta2NormSeries theta2NormSeries :=
  Classical.epsilon_spec theta2NormSeries_exists_unique.exists

theorem eq_theta2NormSeries_of_isTheta2NormSeries {T : PowerSeries ℤ}
    (hT : IsTheta2NormSeries T) : T = theta2NormSeries :=
  hT.unique isTheta2NormSeries_theta2NormSeries

theorem psiSeries_exists_unique : ∃! P : PowerSeries ℤ, IsPsiSeries P := by
  refine existsUnique_hasSum_X_pow (fun n : ℕ => n * (n + 1) / 2)
    (fun d => Finset.range (d + 2)) fun n => ?_
  rw [Finset.mem_range]
  rcases n with _ | k
  · simp
  · have h2 : (k + 1) * 2 ≤ (k + 1) * (k + 1 + 1) := Nat.mul_le_mul_left (k + 1) (by omega)
    omega

theorem isPsiSeries_psiSeries : IsPsiSeries psiSeries :=
  Classical.epsilon_spec psiSeries_exists_unique.exists

theorem eq_psiSeries_of_isPsiSeries {P : PowerSeries ℤ} (hP : IsPsiSeries P) :
    P = psiSeries :=
  hP.unique isPsiSeries_psiSeries

theorem squaresSeries_exists_unique : ∃! S : PowerSeries ℤ, IsSquaresSeries S := by
  refine existsUnique_hasSum_X_pow (fun n : ℕ => n ^ 2)
    (fun d => Finset.range (d + 1)) fun n => ?_
  rw [Finset.mem_range]
  rcases n with _ | k <;> [simp; nlinarith]

theorem isSquaresSeries_squaresSeries : IsSquaresSeries squaresSeries :=
  Classical.epsilon_spec squaresSeries_exists_unique.exists

theorem eq_squaresSeries_of_isSquaresSeries {S : PowerSeries ℤ} (hS : IsSquaresSeries S) :
    S = squaresSeries :=
  hS.unique isSquaresSeries_squaresSeries

theorem A0Series_exists_unique : ∃! A : PowerSeries ℤ, IsA0Series A := by
  refine existsUnique_hasSum_X_pow pentagonal
    (fun d => Finset.Icc (-((d : ℤ) + 1)) ((d : ℤ) + 1)) fun m => ?_
  rw [Finset.mem_Icc]
  have h := two_mul_natCast_pentagonal m
  rcases le_or_gt 0 m with hm | hm
  · have h2 : 2 * m ≤ m * (3 * m - 1) := by nlinarith [sq_nonneg (m - 1)]
    omega
  · have h2 : -2 * m ≤ m * (3 * m - 1) := by nlinarith [sq_nonneg m]
    omega

theorem isA0Series_A0Series : IsA0Series A0Series :=
  Classical.epsilon_spec A0Series_exists_unique.exists

theorem eq_A0Series_of_isA0Series {A : PowerSeries ℤ} (hA : IsA0Series A) :
    A = A0Series :=
  hA.unique isA0Series_A0Series

@[simp]
theorem constantCoeff_theta3Series : PowerSeries.constantCoeff theta3Series = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_of_hasSum_X_pow isTheta3Series_theta3Series ({0} : Finset ℤ) fun m hm => by
      rw [Finset.mem_singleton]
      have h0 : m.natAbs = 0 := by nlinarith
      exact Int.natAbs_eq_zero.mp h0,
    Finset.sum_singleton]
  simp

theorem isUnit_theta3Series : IsUnit theta3Series := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_theta3Series]
  exact isUnit_one

theorem theta3Series_ne_zero : theta3Series ≠ 0 := by
  intro h0
  have hc := constantCoeff_theta3Series
  rw [h0, map_zero] at hc
  exact zero_ne_one hc

@[simp]
theorem constantCoeff_psiSeries : PowerSeries.constantCoeff psiSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_of_hasSum_X_pow isPsiSeries_psiSeries ({0} : Finset ℕ) fun n hn => by
      rw [Finset.mem_singleton]
      rcases n with _ | k
      · rfl
      · have h2 : 2 ≤ (k + 1) * (k + 1 + 1) := by nlinarith
        omega,
    Finset.sum_singleton]
  simp

theorem isUnit_psiSeries : IsUnit psiSeries := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_psiSeries]
  exact isUnit_one

theorem psiSeries_ne_zero : psiSeries ≠ 0 := by
  intro h0
  have hc := constantCoeff_psiSeries
  rw [h0, map_zero] at hc
  exact zero_ne_one hc

@[simp]
theorem constantCoeff_squaresSeries : PowerSeries.constantCoeff squaresSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_of_hasSum_X_pow isSquaresSeries_squaresSeries ({0} : Finset ℕ) fun n hn => by
      rw [Finset.mem_singleton]
      nlinarith,
    Finset.sum_singleton]
  simp

theorem isUnit_squaresSeries : IsUnit squaresSeries := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_squaresSeries]
  exact isUnit_one

@[simp]
theorem constantCoeff_psiOblSeries : PowerSeries.constantCoeff psiOblSeries = 1 := by
  simp [psiOblSeries]

@[simp]
theorem constantCoeff_A0Series : PowerSeries.constantCoeff A0Series = 1 := by
  have hp0 : pentagonal 0 = 0 := by simp [pentagonal_def]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_of_hasSum_X_pow isA0Series_A0Series ({0} : Finset ℤ) fun m hm => by
      rw [Finset.mem_singleton]
      have h0 : pentagonal m = 0 := by omega
      exact pentagonal_injective (h0.trans hp0.symm),
    Finset.sum_singleton, hp0]
  simp

theorem isUnit_A0Series : IsUnit A0Series := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_A0Series]
  exact isUnit_one

theorem hasSum_expand_int {ι : Type*} {f : ι → PowerSeries ℤ} {T : PowerSeries ℤ}
    (q : ℕ) (hq : q ≠ 0) (hf : HasSum f T) :
    HasSum (fun i => PowerSeries.expand q hq (f i)) (PowerSeries.expand q hq T) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ] at hf ⊢
  intro d
  simp_rw [PowerSeries.coeff_expand q hq]
  by_cases hdvd : q ∣ d
  · simpa [ite_eq_left hdvd] using hf (d / q)
  · simp_rw [ite_eq_right hdvd]
    exact hasSum_zero

theorem theta2NormSeries_eq_two_mul_expand_psiSeries :
    theta2NormSeries = 2 * PowerSeries.expand 2 (Nat.succ_ne_zero 1) psiSeries := by
  have h1 := isTheta2NormSeries_theta2NormSeries.nat_add_neg_add_one
  have hexp := hasSum_expand_int 2 (Nat.succ_ne_zero 1) isPsiSeries_psiSeries
  have h2 := hexp.add hexp
  refine h1.unique (by
    rw [two_mul]
    refine h2.congr_fun fun n => ?_
    have heven : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have hneg : (-(n : ℤ) - 1) = -((n : ℤ) + 1) := by ring
    simp only [map_pow, PowerSeries.expand_X, ← pow_mul, heven, ← hneg, oblongExp_natCast,
      oblongExp_neg_succ])

@[simp]
theorem constantCoeff_theta2NormSeries : PowerSeries.constantCoeff theta2NormSeries = 2 := by
  rw [theta2NormSeries_eq_two_mul_expand_psiSeries, map_mul, map_ofNat,
    PowerSeries.constantCoeff_expand, constantCoeff_psiSeries, mul_one]

theorem squaresSeries_eq_quadrasection :
    squaresSeries =
      PowerSeries.expand 4 (Nat.succ_ne_zero 3) squaresSeries +
        PowerSeries.X * PowerSeries.expand 4 (Nat.succ_ne_zero 3) psiOblSeries := by
  ext d
  have hsq := coeff_of_hasSum_X_pow isSquaresSeries_squaresSeries (d := d)
    (Finset.range (2 * (d + 1))) fun n hn => by
      rw [Finset.mem_range]
      have : n ≤ n * n := Nat.le_mul_self n
      rw [sq] at hn
      omega
  rw [Theta3Aux.sum_range_two_mul] at hsq
  have hev : HasSum (fun k : ℕ => (PowerSeries.X ^ ((2 * k) ^ 2) : PowerSeries ℤ))
      (PowerSeries.expand 4 (Nat.succ_ne_zero 3) squaresSeries) := by
    refine (hasSum_expand_int 4 (Nat.succ_ne_zero 3) isSquaresSeries_squaresSeries).congr_fun
      fun k => ?_
    simp only [map_pow, PowerSeries.expand_X, ← pow_mul]
    congr 1; ring
  have hod : HasSum (fun k : ℕ => (PowerSeries.X ^ ((2 * k + 1) ^ 2) : PowerSeries ℤ))
      (PowerSeries.X * PowerSeries.expand 4 (Nat.succ_ne_zero 3) psiOblSeries) := by
    have hp := hasSum_expand_int 4 (Nat.succ_ne_zero 3)
      (hasSum_expand_int 2 (Nat.succ_ne_zero 1) isPsiSeries_psiSeries)
    refine (hp.mul_left PowerSeries.X).congr_fun fun k => ?_
    simp only [map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_succ']
    have heven : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    congr 1; rw [heven]; ring
  have hev_c := coeff_of_hasSum_X_pow hev (d := d) (Finset.range (d + 1)) fun k hk => by
    rw [Finset.mem_range]
    have : 2 * k ≤ 2 * k * (2 * k) := Nat.le_mul_self (2 * k)
    rw [sq] at hk
    omega
  have hod_c := coeff_of_hasSum_X_pow hod (d := d) (Finset.range (d + 1)) fun k hk => by
    rw [Finset.mem_range]
    have : 2 * k + 1 ≤ (2 * k + 1) * (2 * k + 1) := Nat.le_mul_self (2 * k + 1)
    rw [sq] at hk
    omega
  rw [map_add, hsq, hev_c, hod_c, ← Finset.sum_add_distrib]

theorem theta3Series_eq_two_mul_squaresSeries_sub_one :
    theta3Series = 2 * squaresSeries - 1 := by
  ext d
  have ht := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp
    isTheta3Series_theta3Series.nat_add_neg_add_one d
  have ht_fin : HasSum
      (fun n : ℕ =>
        ((PowerSeries.X ^ ((n : ℤ).natAbs ^ 2) : PowerSeries ℤ) +
          (PowerSeries.X ^ ((-((n : ℤ) + 1)).natAbs ^ 2) : PowerSeries ℤ)).coeff d)
      (∑ n ∈ Finset.range (d + 1),
        (((PowerSeries.X ^ (n ^ 2) : PowerSeries ℤ)).coeff d +
          ((PowerSeries.X ^ ((n + 1) ^ 2) : PowerSeries ℤ)).coeff d)) := by
    have hcongr :
        (fun n : ℕ =>
          ((PowerSeries.X ^ ((n : ℤ).natAbs ^ 2) : PowerSeries ℤ) +
            (PowerSeries.X ^ ((-((n : ℤ) + 1)).natAbs ^ 2) : PowerSeries ℤ)).coeff d) =
          fun n : ℕ =>
            ((PowerSeries.X ^ (n ^ 2) : PowerSeries ℤ)).coeff d +
              ((PowerSeries.X ^ ((n + 1) ^ 2) : PowerSeries ℤ)).coeff d := by
      ext n
      have hn0 : (n : ℤ).natAbs = n := Int.natAbs_natCast n
      have hn1 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [map_add, hn0, hn1]
    rw [hcongr]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    have hge : d + 1 ≤ n := by rw [Finset.mem_range] at hn; omega
    have h1 : d ≠ n ^ 2 := by
      have : n ≤ n * n := Nat.le_mul_self n
      rw [sq]; omega
    have h2 : d ≠ (n + 1) ^ 2 := by
      have : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_self (n + 1)
      rw [sq]; omega
    rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, ite_eq_right h1, ite_eq_right h2,
      add_zero]
  have hsq1 := coeff_of_hasSum_X_pow isSquaresSeries_squaresSeries (d := d)
    (Finset.range (d + 1)) fun n hn => by
      rw [Finset.mem_range]
      have : n ≤ n * n := Nat.le_mul_self n
      rw [sq] at hn; omega
  have hsq2 := coeff_of_hasSum_X_pow isSquaresSeries_squaresSeries (d := d)
    (Finset.range (d + 2)) fun n hn => by
      rw [Finset.mem_range]
      have : n ≤ n * n := Nat.le_mul_self n
      rw [sq] at hn; omega
  rw [Finset.sum_range_succ' _ (d + 1), show (0 : ℕ) ^ 2 = 0 from rfl, pow_zero] at hsq2
  rw [ht.unique ht_fin, Finset.sum_add_distrib, ← hsq1, map_sub,
    show (2 : PowerSeries ℤ) * squaresSeries = squaresSeries + squaresSeries from two_mul _,
    map_add]
  linarith

theorem theta3Series_eq_quadrasection :
    theta3Series =
      PowerSeries.expand 4 (Nat.succ_ne_zero 3) theta3Series +
        PowerSeries.X * PowerSeries.expand 4 (Nat.succ_ne_zero 3) theta2NormSeries := by
  rw [theta3Series_eq_two_mul_squaresSeries_sub_one, theta2NormSeries_eq_two_mul_expand_psiSeries,
    map_sub, map_mul, map_ofNat, map_one, map_mul, map_ofNat]
  conv_lhs => rw [squaresSeries_eq_quadrasection]
  unfold psiOblSeries
  ring

theorem psiSeries_eq_trisection :
    psiSeries =
      PowerSeries.expand 3 (Nat.succ_ne_zero 2) A0Series +
        PowerSeries.X * PowerSeries.expand 9 (Nat.succ_ne_zero 8) psiSeries := by
  ext d
  set K := d + 2
  have hpsi := coeff_of_hasSum_X_pow isPsiSeries_psiSeries (d := d)
    (Finset.range (3 * K)) fun n hn => by
      rw [Finset.mem_range]
      rcases n with _ | k
      · omega
      · have h2 : (k + 1) * 2 ≤ (k + 1) * (k + 1 + 1) := Nat.mul_le_mul_left (k + 1) (by omega)
        omega
  rw [Theta3Aux.sum_range_three_mul] at hpsi
  have hA0_pair : HasSum
      (fun k : ℕ =>
        (PowerSeries.X ^ (3 * pentagonal (-(k : ℤ))) : PowerSeries ℤ) +
          (PowerSeries.X ^ (3 * pentagonal ((k : ℤ) + 1)) : PowerSeries ℤ))
      (PowerSeries.expand 3 (Nat.succ_ne_zero 2) A0Series) := by
    have hneg : HasSum
        (fun m : ℤ => (PowerSeries.X ^ (3 * pentagonal (-m)) : PowerSeries ℤ))
        (PowerSeries.expand 3 (Nat.succ_ne_zero 2) A0Series) := by
      have hexp : HasSum
          (fun m : ℤ => (PowerSeries.X ^ (3 * pentagonal m) : PowerSeries ℤ))
          (PowerSeries.expand 3 (Nat.succ_ne_zero 2) A0Series) := by
        refine (hasSum_expand_int 3 (Nat.succ_ne_zero 2) isA0Series_A0Series).congr_fun fun m => ?_
        simp [map_pow, PowerSeries.expand_X, ← pow_mul]
      rwa [← neg_injective.hasSum_iff (fun x hx => absurd ⟨-x, neg_neg x⟩ hx)] at hexp
    refine hneg.nat_add_neg_add_one.congr_fun fun k => ?_
    simp [neg_neg, add_comm]
  have hA0_coeff : (PowerSeries.expand 3 (Nat.succ_ne_zero 2) A0Series).coeff d =
      ∑ k ∈ Finset.range K,
        (((PowerSeries.X ^ (3 * k * (3 * k + 1) / 2) : PowerSeries ℤ)).coeff d +
          ((PowerSeries.X ^ ((3 * k + 2) * (3 * k + 2 + 1) / 2) : PowerSeries ℤ)).coeff d) := by
    have hd := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hA0_pair d
    have hexp1 : ∀ k : ℕ, 3 * pentagonal (-(k : ℤ)) = 3 * k * (3 * k + 1) / 2 := by
      intro k
      apply Nat.cast_injective (R := ℤ)
      have hp := two_mul_natCast_pentagonal_neg (k : ℤ)
      obtain ⟨r, hr⟩ := Nat.even_mul_succ_self (3 * k)
      have hdiv : 3 * k * (3 * k + 1) / 2 = r := by omega
      rw [hdiv]
      push_cast at hp ⊢
      have hrZ : (3 * (k : ℤ)) * (3 * (k : ℤ) + 1) = 2 * (r : ℤ) := by
        exact_mod_cast hr.trans (two_mul r).symm
      linarith
    have hexp2 : ∀ k : ℕ, 3 * pentagonal ((k : ℤ) + 1) = (3 * k + 2) * (3 * k + 2 + 1) / 2 := by
      intro k
      apply Nat.cast_injective (R := ℤ)
      have hp := two_mul_natCast_pentagonal ((k : ℤ) + 1)
      obtain ⟨r, hr⟩ := Nat.even_mul_succ_self (3 * k + 2)
      have hdiv : (3 * k + 2) * (3 * k + 2 + 1) / 2 = r := by omega
      rw [hdiv]
      push_cast at hp ⊢
      have hrZ : (3 * (k : ℤ) + 2) * (3 * (k : ℤ) + 2 + 1) = 2 * (r : ℤ) := by
        exact_mod_cast hr.trans (two_mul r).symm
      linarith
    have hfin : HasSum
        (fun k : ℕ =>
          ((PowerSeries.X ^ (3 * pentagonal (-(k : ℤ))) : PowerSeries ℤ) +
            (PowerSeries.X ^ (3 * pentagonal ((k : ℤ) + 1)) : PowerSeries ℤ)).coeff d)
        (∑ k ∈ Finset.range K,
          (((PowerSeries.X ^ (3 * k * (3 * k + 1) / 2) : PowerSeries ℤ)).coeff d +
            ((PowerSeries.X ^ ((3 * k + 2) * (3 * k + 2 + 1) / 2) : PowerSeries ℤ)).coeff d)) := by
      have hcongr :
          (fun k : ℕ =>
            ((PowerSeries.X ^ (3 * pentagonal (-(k : ℤ))) : PowerSeries ℤ) +
              (PowerSeries.X ^ (3 * pentagonal ((k : ℤ) + 1)) : PowerSeries ℤ)).coeff d) =
            fun k : ℕ =>
              ((PowerSeries.X ^ (3 * k * (3 * k + 1) / 2) : PowerSeries ℤ)).coeff d +
                ((PowerSeries.X ^ ((3 * k + 2) * (3 * k + 2 + 1) / 2) : PowerSeries ℤ)).coeff d := by
        ext k; simp [map_add, hexp1 k, hexp2 k]
      rw [hcongr]
      refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
      have hge : K ≤ k := by rw [Finset.mem_range] at hk; omega
      have hgt1 : d < 3 * k * (3 * k + 1) / 2 := by
        have h2 : 3 * k * 2 ≤ 3 * k * (3 * k + 1) := Nat.mul_le_mul_left (3 * k) (by omega)
        omega
      have hgt2 : d < (3 * k + 2) * (3 * k + 2 + 1) / 2 := by
        have h2 : (3 * k + 2) * 2 ≤ (3 * k + 2) * (3 * k + 2 + 1) :=
          Nat.mul_le_mul_left (3 * k + 2) (by omega)
        omega
      rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, ite_eq_right (by omega),
        ite_eq_right (by omega), add_zero]
    exact hd.unique hfin
  have hpsi9 : HasSum
      (fun k : ℕ => (PowerSeries.X ^ ((3 * k + 1) * (3 * k + 1 + 1) / 2) : PowerSeries ℤ))
      (PowerSeries.X * PowerSeries.expand 9 (Nat.succ_ne_zero 8) psiSeries) := by
    refine ((hasSum_expand_int 9 (Nat.succ_ne_zero 8) isPsiSeries_psiSeries).mul_left
      PowerSeries.X).congr_fun fun k => ?_
    simp only [map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_succ']
    congr 1
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self k
    have hdiv1 : k * (k + 1) / 2 = r := by omega
    have hdiv2 : (3 * k + 1) * (3 * k + 1 + 1) = (9 * r + 1) * 2 := by
      calc
        (3 * k + 1) * (3 * k + 1 + 1) = 9 * (k * (k + 1)) + 2 := by ring
        _ = 9 * (r + r) + 2 := by rw [hr]
        _ = (9 * r + 1) * 2 := by ring
    rw [hdiv1, hdiv2, Nat.mul_div_cancel _ (Nat.succ_pos 1)]
  have hpsi9_coeff :
      (PowerSeries.X * PowerSeries.expand 9 (Nat.succ_ne_zero 8) psiSeries).coeff d =
        ∑ k ∈ Finset.range K,
          ((PowerSeries.X ^ ((3 * k + 1) * (3 * k + 1 + 1) / 2) : PowerSeries ℤ)).coeff d := by
    refine coeff_of_hasSum_X_pow hpsi9 (Finset.range K) fun k hk => ?_
    rw [Finset.mem_range]
    have h2 : (3 * k + 1) * 2 ≤ (3 * k + 1) * (3 * k + 1 + 1) :=
      Nat.mul_le_mul_left (3 * k + 1) (by omega)
    omega
  rw [map_add, hpsi, hA0_coeff, hpsi9_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-! ### 4. Unified `(p, s)` Bilateral Rothe Specialization & Jacobi Products -/

namespace Theta3Aux

@[simp]
theorem qBinom_zero_right {A : Type*} [CommRing A] (q : A) (m : ℕ) : qBinom q m 0 = 1 := by
  cases m <;> rfl

theorem qBinom_eq_zero_of_lt {A : Type*} [CommRing A] (q : A) {m j : ℕ} (h : m < j) :
    qBinom q m j = 0 := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [qBinom, ih (by omega : m < j), ih (by omega : m < j + 1), mul_zero, add_zero]

@[simp]
theorem qBinom_self {A : Type*} [CommRing A] (q : A) (m : ℕ) : qBinom q m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [qBinom, ih, qBinom_eq_zero_of_lt q (Nat.lt_succ_self m)]

theorem qFact_mul_qBinom {A : Type*} [CommRing A] (q : A) {m j : ℕ} (hj : j ≤ m) :
    qFact q j * qFact q (m - j) * qBinom q m j = qFact q m := by
  induction m generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      rcases eq_or_lt_of_le hj with hjeq | hjlt
      · obtain rfl : j = m := by omega
        simp
      · have hjle : j ≤ m := by omega
        have hj1le : j + 1 ≤ m := by omega
        have hsub1 : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
        have hsub2 : m - j = m - (j + 1) + 1 := by omega
        rw [hsub1, qBinom, mul_add]
        have ht1 : qFact q (j + 1) * qFact q (m - j) * qBinom q m j =
            (1 - q ^ (j + 1)) * qFact q m := by
          rw [qFact_succ q j]
          calc
            (qFact q j * (1 - q ^ (j + 1))) * qFact q (m - j) * qBinom q m j
                = (1 - q ^ (j + 1)) * (qFact q j * qFact q (m - j) * qBinom q m j) := by ring
            _ = (1 - q ^ (j + 1)) * qFact q m := by rw [ih hjle]
        have ht2 : qFact q (j + 1) * qFact q (m - j) * (q ^ (j + 1) * qBinom q m (j + 1)) =
            q ^ (j + 1) * (1 - q ^ (m - j)) * qFact q m := by
          rw [hsub2, qFact_succ q (m - (j + 1)), ← hsub2]
          calc
            qFact q (j + 1) * (qFact q (m - (j + 1)) * (1 - q ^ (m - j))) *
                  (q ^ (j + 1) * qBinom q m (j + 1))
                = q ^ (j + 1) * (1 - q ^ (m - j)) *
                    (qFact q (j + 1) * qFact q (m - (j + 1)) * qBinom q m (j + 1)) := by ring
            _ = q ^ (j + 1) * (1 - q ^ (m - j)) * qFact q m := by rw [ih hj1le]
        rw [ht1, ht2, qFact_succ q m]
        have hpow : q ^ (j + 1) * q ^ (m - j) = q ^ (m + 1) := by
          rw [← pow_add, show j + 1 + (m - j) = m + 1 by omega]
        calc
          (1 - q ^ (j + 1)) * qFact q m + q ^ (j + 1) * (1 - q ^ (m - j)) * qFact q m
              = (1 - q ^ (j + 1) * q ^ (m - j)) * qFact q m := by ring
          _ = qFact q m * (1 - q ^ (m + 1)) := by rw [hpow, mul_comm]

theorem qFact_X_pow_ne_zero {step : ℕ} (hstep : 1 ≤ step) (m : ℕ) :
    qFact ((PowerSeries.X : PowerSeries ℤ) ^ step) m ≠ 0 := by
  intro h0
  have hs : step ≠ 0 := Nat.ne_of_gt hstep
  have hc : PowerSeries.constantCoeff (qFact ((PowerSeries.X : PowerSeries ℤ) ^ step) m) = 1 := by
    rw [← expand_qFact step hs m, PowerSeries.constantCoeff_expand]
    simp [qFact, map_prod]
  rw [h0, map_zero] at hc
  exact zero_ne_one hc

theorem qFact_N_mul_qBinom_two_mul {step N j : ℕ} (hstep : 1 ≤ step) (hj : j ≤ 2 * N) :
    qFact ((PowerSeries.X : PowerSeries ℤ) ^ step) N *
        qBinom ((PowerSeries.X : PowerSeries ℤ) ^ step) (2 * N) j =
      (∏ k ∈ Finset.Ico (min j (2 * N - j)) N,
          (1 - ((PowerSeries.X : PowerSeries ℤ) ^ step) ^ (k + 1))) *
        (∏ k ∈ Finset.Ico (max j (2 * N - j)) (2 * N),
          (1 - ((PowerSeries.X : PowerSeries ℤ) ^ step) ^ (k + 1))) := by
  set Q : PowerSeries ℤ := (PowerSeries.X : PowerSeries ℤ) ^ step
  set a := min j (2 * N - j)
  set b := max j (2 * N - j)
  have haN : a ≤ N := by omega
  have hb2N : b ≤ 2 * N := by omega
  have hab_prod : qFact Q a * qFact Q b = qFact Q j * qFact Q (2 * N - j) := by
    rcases le_total j (2 * N - j) with hle | hle
    · simp [a, b, min_eq_left hle, max_eq_right hle]
    · simp [a, b, min_eq_right hle, max_eq_left hle, mul_comm]
  have hsplitN : qFact Q N = qFact Q a * ∏ k ∈ Finset.Ico a N, (1 - Q ^ (k + 1)) :=
    (Finset.prod_range_mul_prod_Ico _ haN).symm
  have hsplit2N : qFact Q (2 * N) = qFact Q b * ∏ k ∈ Finset.Ico b (2 * N), (1 - Q ^ (k + 1)) :=
    (Finset.prod_range_mul_prod_Ico _ hb2N).symm
  apply mul_left_cancel₀ (mul_ne_zero (qFact_X_pow_ne_zero hstep a) (qFact_X_pow_ne_zero hstep b))
  calc
    qFact Q a * qFact Q b * (qFact Q N * qBinom Q (2 * N) j)
        = qFact Q N * (qFact Q j * qFact Q (2 * N - j) * qBinom Q (2 * N) j) := by
          rw [hab_prod]; ring
    _ = qFact Q N * qFact Q (2 * N) := by rw [qFact_mul_qBinom Q hj]
    _ = qFact Q a * qFact Q b *
          ((∏ k ∈ Finset.Ico a N, (1 - Q ^ (k + 1))) *
            ∏ k ∈ Finset.Ico b (2 * N), (1 - Q ^ (k + 1))) := by
          rw [hsplitN, hsplit2N]; ring

theorem tri_pred_add (r : ℕ) : r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
  cases r with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h : (m + 1 + 1) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
    rw [h, Nat.add_mul_div_right _ _ (Nat.succ_pos 1)]

def rotheCoeff {A : Type*} [CommRing A] (q a : A) (M k : ℕ) : A :=
  (-1) ^ (M - k) * q ^ ((M - k) * (M - k - 1) / 2) * qBinom q M k * a ^ k

theorem rotheCoeff_eq_zero_of_lt {A : Type*} [CommRing A] (q a : A) {M k : ℕ} (h : M < k) :
    rotheCoeff q a M k = 0 := by
  simp [rotheCoeff, qBinom_eq_zero_of_lt q h]

theorem prod_sub_pow_eq_sum_rotheCoeff {A : Type*} [CommRing A] (q a : A) (M : ℕ) :
    ∏ i ∈ Finset.range M, (a - q ^ i) =
      ∑ k ∈ Finset.range (M + 1), rotheCoeff q a M k := by
  induction M with
  | zero => simp [rotheCoeff]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, mul_sub, Finset.sum_mul, Finset.sum_mul]
    have hpad :
        ∑ k ∈ Finset.range (M + 1), rotheCoeff q a M k * q ^ M =
          (∑ j ∈ Finset.range (M + 1), rotheCoeff q a M (j + 1) * q ^ M) +
            rotheCoeff q a M 0 * q ^ M := by
      have hzero : rotheCoeff q a M (M + 1) * q ^ M = 0 := by
        rw [rotheCoeff_eq_zero_of_lt q a (Nat.lt_succ_self M), zero_mul]
      rw [← add_zero (∑ k ∈ Finset.range (M + 1), rotheCoeff q a M k * q ^ M), ← hzero,
        ← Finset.sum_range_succ (fun k => rotheCoeff q a M k * q ^ M) (M + 1),
        Finset.sum_range_succ' (fun k => rotheCoeff q a M k * q ^ M) (M + 1)]
    rw [hpad, Finset.sum_range_succ' (rotheCoeff q a (M + 1)) (M + 1)]
    have h0 : -(rotheCoeff q a M 0 * q ^ M) = rotheCoeff q a (M + 1) 0 := by
      simp only [rotheCoeff, Nat.sub_zero, Nat.add_sub_cancel, qBinom_zero_right, pow_zero,
        mul_one]
      rw [← tri_pred_add M, pow_succ (-1 : A) M, pow_add]
      ring
    have hstep :
        ∑ j ∈ Finset.range (M + 1),
            (rotheCoeff q a M j * a - rotheCoeff q a M (j + 1) * q ^ M) =
          ∑ j ∈ Finset.range (M + 1), rotheCoeff q a (M + 1) (j + 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hjle with rfl | hjlt
      · simp [rotheCoeff, qBinom_eq_zero_of_lt q (Nat.lt_succ_self j), pow_succ]
      · set r := M - (j + 1)
        have hM1 : M + 1 - (j + 1) = r + 1 := by omega
        have hMj : M - j = r + 1 := by omega
        have hMr : M = r + (j + 1) := by omega
        have hexp : r * (r - 1) / 2 + M = (r + 1) * r / 2 + (j + 1) := by
          rw [hMr, ← add_assoc, tri_pred_add]
        simp only [rotheCoeff, hM1, hMj, show M - (j + 1) = r from rfl, qBinom]
        have hq : q ^ (r * (r - 1) / 2) * q ^ M = q ^ ((r + 1) * r / 2) * q ^ (j + 1) := by
          rw [← pow_add, hexp, pow_add]
        calc
          (-1) ^ (r + 1) * q ^ ((r + 1) * r / 2) * qBinom q M j * a ^ j * a -
                (-1) ^ r * q ^ (r * (r - 1) / 2) * qBinom q M (j + 1) * a ^ (j + 1) * q ^ M
              = (-1) ^ (r + 1) * q ^ ((r + 1) * r / 2) * qBinom q M j * a ^ (j + 1) -
                  (-1) ^ r * (q ^ (r * (r - 1) / 2) * q ^ M) *
                    qBinom q M (j + 1) * a ^ (j + 1) := by
                  rw [pow_succ a j]; ring
          _ = (-1) ^ (r + 1) * q ^ ((r + 1) * r / 2) *
                (qBinom q M j + q ^ (j + 1) * qBinom q M (j + 1)) * a ^ (j + 1) := by
                rw [hq, pow_succ (-1 : A) r]; ring
    rw [← hstep, Finset.sum_sub_distrib, ← h0]
    ring

def quadExp (p s : ℕ) (m : ℤ) : ℕ :=
  ((p : ℤ) * (m * (m + 1) / 2) - (s : ℤ) * m).toNat

theorem two_mul_natCast_quadExp {p s : ℕ} (hs : s ≤ p) (m : ℤ) :
    2 * (quadExp p s m : ℤ) = (p : ℤ) * m * (m + 1) - 2 * (s : ℤ) * m := by
  have hev : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self m)
  have hnonneg : 0 ≤ (p : ℤ) * (m * (m + 1) / 2) - (s : ℤ) * m := by
    have h2 : 2 * ((p : ℤ) * (m * (m + 1) / 2) - (s : ℤ) * m) =
        m * ((p : ℤ) * m + (p : ℤ) - 2 * (s : ℤ)) := by
      calc
        2 * ((p : ℤ) * (m * (m + 1) / 2) - (s : ℤ) * m)
            = (p : ℤ) * (2 * (m * (m + 1) / 2)) - 2 * (s : ℤ) * m := by ring
        _ = (p : ℤ) * (m * (m + 1)) - 2 * (s : ℤ) * m := by rw [hev]
        _ = m * ((p : ℤ) * m + (p : ℤ) - 2 * (s : ℤ)) := by ring
    have hsp : (s : ℤ) ≤ (p : ℤ) := by exact_mod_cast hs
    rcases le_or_gt 0 m with hm | hm
    · rcases eq_or_lt_of_le hm with rfl | hpos
      · simp
      · have hlin : 0 ≤ (p : ℤ) * m + (p : ℤ) - 2 * (s : ℤ) := by nlinarith
        have hprod := mul_nonneg hm hlin
        omega
    · have hlin : (p : ℤ) * m + (p : ℤ) - 2 * (s : ℤ) ≤ 0 := by
        have hp0 : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
        have hs0 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
        nlinarith
      have hprod := mul_nonneg_of_nonpos_of_nonpos (by omega : m ≤ 0) hlin
      omega
  rw [quadExp, Int.toNat_of_nonneg hnonneg]
  calc
    2 * ((p : ℤ) * (m * (m + 1) / 2) - (s : ℤ) * m)
        = (p : ℤ) * (2 * (m * (m + 1) / 2)) - 2 * (s : ℤ) * m := by ring
    _ = (p : ℤ) * (m * (m + 1)) - 2 * (s : ℤ) * m := by rw [hev]
    _ = (p : ℤ) * m * (m + 1) - 2 * (s : ℤ) * m := by ring

theorem two_mul_nat_pred_div_two (r : ℕ) :
    2 * ((r * (r - 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  cases r with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
    have hdiv : (m + 1) * m / 2 = k := by rw [Nat.mul_comm]; omega
    rw [hdiv]
    have hkZ : (m : ℤ) * ((m : ℤ) + 1) = 2 * (k : ℤ) := by
      exact_mod_cast hk.trans (two_mul k).symm
    push_cast
    linarith

theorem bilateral_rothe_exp {p s M k : ℕ} (hM : 1 ≤ M) (hs : s ≤ p) (hk : k ≤ 2 * M) :
    p * ((2 * M - k) * (2 * M - k - 1) / 2) + (p * M - s) * k =
      (p * (M * (M - 1) / 2) + M * (p * M - s)) + quadExp p s ((k : ℤ) - (M : ℤ)) := by
  apply Nat.cast_injective (R := ℤ)
  have h1 := two_mul_nat_pred_div_two (2 * M - k)
  have h2 := two_mul_nat_pred_div_two M
  have h3 := two_mul_natCast_quadExp hs ((k : ℤ) - (M : ℤ))
  have hsub1 : ((2 * M - k : ℕ) : ℤ) = 2 * (M : ℤ) - (k : ℤ) := by omega
  have hspM : s ≤ p * M := le_trans hs (Nat.le_mul_of_pos_right p hM)
  have hsub2 : ((p * M - s : ℕ) : ℤ) = (p : ℤ) * (M : ℤ) - (s : ℤ) := by omega
  rw [hsub1] at h1
  simp only [Nat.cast_add, Nat.cast_mul, hsub2]
  have hring :
      (p : ℤ) * ((2 * (M : ℤ) - (k : ℤ)) * (2 * (M : ℤ) - (k : ℤ) - 1)) +
          2 * (((p : ℤ) * (M : ℤ) - (s : ℤ)) * (k : ℤ)) =
        (p : ℤ) * ((M : ℤ) * ((M : ℤ) - 1)) +
          2 * ((M : ℤ) * ((p : ℤ) * (M : ℤ) - (s : ℤ))) +
          ((p : ℤ) * ((k : ℤ) - (M : ℤ)) * ((k : ℤ) - (M : ℤ) + 1) -
            2 * (s : ℤ) * ((k : ℤ) - (M : ℤ))) := by ring
  nlinarith

theorem bilateral_rothe_finite {p s M : ℕ} (hM : 1 ≤ M) (hs : s ≤ p) :
    (∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s))) *
        (∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s))) =
      ∑ k ∈ Finset.range (2 * M + 1),
        (PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ)) *
          qBinom ((PowerSeries.X : PowerSeries ℤ) ^ p) (2 * M) k := by
  set Q : PowerSeries ℤ := (PowerSeries.X : PowerSeries ℤ) ^ p
  set a : PowerSeries ℤ := -((PowerSeries.X : PowerSeries ℤ) ^ (p * M - s))
  set E : ℕ := p * (M * (M - 1) / 2) + M * (p * M - s)
  have hbase := prod_sub_pow_eq_sum_rotheCoeff Q a (2 * M)
  rw [show 2 * M = M + M by omega, Finset.prod_range_add] at hbase
  have hlow :
      ∏ i ∈ Finset.range M, (a - Q ^ i) =
        (-1 : PowerSeries ℤ) ^ M * (PowerSeries.X : PowerSeries ℤ) ^ (p * (M * (M - 1) / 2)) *
          ∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s)) := by
    rw [← Finset.prod_range_reflect (fun i => a - Q ^ i) M]
    have hcongr :
        ∏ j ∈ Finset.range M, (a - Q ^ (M - 1 - j)) =
          ∏ j ∈ Finset.range M,
            (((-1 : PowerSeries ℤ) * Q ^ (M - 1 - j)) *
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s))) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjlt : j < M := Finset.mem_range.mp hj
      have hsj : s ≤ p * (j + 1) := le_trans hs (Nat.le_mul_of_pos_right p (Nat.succ_pos j))
      have hexp : p * (M - 1 - j) + (p * (j + 1) - s) = p * M - s := by
        have hsum : (M - 1 - j) + (j + 1) = M := by omega
        have hm := congrArg (p * ·) hsum
        rw [Nat.mul_add] at hm
        omega
      have hpow : Q ^ (M - 1 - j) * (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s) =
          (PowerSeries.X : PowerSeries ℤ) ^ (p * M - s) := by
        simp only [Q, ← pow_mul, ← pow_add, hexp]
      simp only [a]
      calc
        -(PowerSeries.X : PowerSeries ℤ) ^ (p * M - s) - Q ^ (M - 1 - j)
            = -(Q ^ (M - 1 - j) * (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s)) -
                Q ^ (M - 1 - j) := by rw [hpow]
        _ = ((-1 : PowerSeries ℤ) * Q ^ (M - 1 - j)) *
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s)) := by ring
    rw [hcongr, Finset.prod_mul_distrib,
      Finset.prod_range_reflect (fun i => (-1 : PowerSeries ℤ) * Q ^ i) M,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
    simp only [Q, ← pow_mul]
  have hhigh :
      ∏ j ∈ Finset.range M, (a - Q ^ (M + j)) =
        (-1 : PowerSeries ℤ) ^ M * (PowerSeries.X : PowerSeries ℤ) ^ (M * (p * M - s)) *
          ∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s)) := by
    have hspM : s ≤ p * M := le_trans hs (Nat.le_mul_of_pos_right p hM)
    have hcongr :
        ∏ j ∈ Finset.range M, (a - Q ^ (M + j)) =
          ∏ j ∈ Finset.range M,
            (((-1 : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (p * M - s)) *
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s))) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hexp : (p * M - s) + (p * j + s) = p * (M + j) := by
        rw [Nat.mul_add]; omega
      have hpow :
          (PowerSeries.X : PowerSeries ℤ) ^ (p * M - s) *
              (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s) =
            Q ^ (M + j) := by
        simp only [Q, ← pow_mul, ← pow_add, hexp]
      simp only [a]
      calc
        -(PowerSeries.X : PowerSeries ℤ) ^ (p * M - s) - Q ^ (M + j)
            = -(PowerSeries.X : PowerSeries ℤ) ^ (p * M - s) -
                (PowerSeries.X : PowerSeries ℤ) ^ (p * M - s) *
                  (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s) := by rw [hpow]
        _ = ((-1 : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (p * M - s)) *
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s)) := by ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_const, Finset.card_range, ← pow_mul, Nat.mul_comm (p * M - s) M]
  have hlhs :
      (∏ i ∈ Finset.range M, (a - Q ^ i)) * (∏ j ∈ Finset.range M, (a - Q ^ (M + j))) =
        (PowerSeries.X : PowerSeries ℤ) ^ E *
          ((∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s))) *
            (∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s)))) := by
    rw [hlow, hhigh]
    have hsgn : (-1 : PowerSeries ℤ) ^ M * (-1 : PowerSeries ℤ) ^ M = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hXE :
        (PowerSeries.X : PowerSeries ℤ) ^ (p * (M * (M - 1) / 2)) *
            (PowerSeries.X : PowerSeries ℤ) ^ (M * (p * M - s)) =
          (PowerSeries.X : PowerSeries ℤ) ^ E := (pow_add _ _ _).symm
    calc
      (-1 : PowerSeries ℤ) ^ M *
            (PowerSeries.X : PowerSeries ℤ) ^ (p * (M * (M - 1) / 2)) *
            (∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s))) *
          ((-1 : PowerSeries ℤ) ^ M *
            (PowerSeries.X : PowerSeries ℤ) ^ (M * (p * M - s)) *
            (∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s))))
          = ((-1 : PowerSeries ℤ) ^ M * (-1 : PowerSeries ℤ) ^ M) *
              ((PowerSeries.X : PowerSeries ℤ) ^ (p * (M * (M - 1) / 2)) *
                (PowerSeries.X : PowerSeries ℤ) ^ (M * (p * M - s))) *
              ((∏ j ∈ Finset.range M,
                  (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s))) *
                (∏ j ∈ Finset.range M,
                  (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s)))) := by ring
      _ = (PowerSeries.X : PowerSeries ℤ) ^ E *
            ((∏ j ∈ Finset.range M,
                (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s))) *
              (∏ j ∈ Finset.range M,
                (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s)))) := by
            rw [hsgn, one_mul, hXE]
  have hrhs :
      ∑ k ∈ Finset.range (M + M + 1), rotheCoeff Q a (M + M) k =
        (PowerSeries.X : PowerSeries ℤ) ^ E *
          ∑ k ∈ Finset.range (2 * M + 1),
            (PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ)) *
              qBinom Q (2 * M) k := by
    rw [show M + M = 2 * M by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hak : a ^ k = (-1 : PowerSeries ℤ) ^ k *
        (PowerSeries.X : PowerSeries ℤ) ^ ((p * M - s) * k) := by
      have ha : a = (-1 : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (p * M - s) := by
        simp [a]
      rw [ha, mul_pow, ← pow_mul]
    have hsgn : (-1 : PowerSeries ℤ) ^ (2 * M - k) * (-1 : PowerSeries ℤ) ^ k = 1 := by
      rw [← pow_add, show 2 * M - k + k = 2 * M by omega, pow_mul, neg_one_sq, one_pow]
    unfold rotheCoeff
    rw [hak]
    simp only [Q, ← pow_mul]
    calc
      (-1 : PowerSeries ℤ) ^ (2 * M - k) *
            (PowerSeries.X : PowerSeries ℤ) ^ (p * ((2 * M - k) * (2 * M - k - 1) / 2)) *
            qBinom ((PowerSeries.X : PowerSeries ℤ) ^ p) (2 * M) k *
          ((-1 : PowerSeries ℤ) ^ k *
            (PowerSeries.X : PowerSeries ℤ) ^ ((p * M - s) * k))
          = ((-1 : PowerSeries ℤ) ^ (2 * M - k) * (-1 : PowerSeries ℤ) ^ k) *
              ((PowerSeries.X : PowerSeries ℤ) ^ (p * ((2 * M - k) * (2 * M - k - 1) / 2)) *
                (PowerSeries.X : PowerSeries ℤ) ^ ((p * M - s) * k)) *
              qBinom ((PowerSeries.X : PowerSeries ℤ) ^ p) (2 * M) k := by ring
      _ = (PowerSeries.X : PowerSeries ℤ) ^ E *
            ((PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ)) *
              qBinom ((PowerSeries.X : PowerSeries ℤ) ^ p) (2 * M) k) := by
            rw [hsgn, one_mul, ← pow_add, bilateral_rothe_exp hM hs hkle, pow_add, mul_assoc]
  rw [hlhs, hrhs] at hbase
  exact PowerSeries.X_pow_mul_cancel hbase

theorem two_mul_le_succ_mul (v : ℕ) : 2 * v ≤ (v + 1) * v := by
  rcases v with _ | w
  · simp
  · exact Nat.mul_le_mul_right (w + 1) (by omega)

theorem quadExp_ge_mul_pred_of_neg {p s v : ℕ} (hs : s ≤ p) :
    p * v ≤ quadExp p s (-((v + 1 : ℕ) : ℤ)) := by
  have h := two_mul_natCast_quadExp hs (-((v + 1 : ℕ) : ℤ))
  have hv : 2 * p * v ≤ p * (v + 1) * v := by
    have := Nat.mul_le_mul_left p (two_mul_le_succ_mul v)
    linarith
  have hvZ : (2 : ℤ) * (p : ℤ) * (v : ℤ) ≤ (p : ℤ) * ((v : ℤ) + 1) * (v : ℤ) := by
    exact_mod_cast hv
  have hs0 : (0 : ℤ) ≤ 2 * (s : ℤ) * ((v : ℤ) + 1) := by positivity
  have hring : (p : ℤ) * (-((v + 1 : ℕ) : ℤ)) * (-((v + 1 : ℕ) : ℤ) + 1) -
      2 * (s : ℤ) * (-((v + 1 : ℕ) : ℤ)) =
      (p : ℤ) * ((v : ℤ) + 1) * (v : ℤ) + 2 * (s : ℤ) * ((v : ℤ) + 1) := by
    push_cast; ring
  rw [hring] at h
  have hleZ : ((p * v : ℕ) : ℤ) ≤ (quadExp p s (-((v + 1 : ℕ) : ℤ)) : ℤ) := by
    rw [Nat.cast_mul]
    linarith
  exact Nat.cast_le.mp hleZ

theorem quadExp_ge_mul_pred_of_pos {p s v : ℕ} (hs : s ≤ p) :
    p * v ≤ quadExp p s ((v + 1 : ℕ) : ℤ) := by
  have h := two_mul_natCast_quadExp hs ((v + 1 : ℕ) : ℤ)
  have hv : 2 * p * v ≤ p * (v + 1) * v := by
    have := Nat.mul_le_mul_left p (two_mul_le_succ_mul v)
    linarith
  have hvZ : (2 : ℤ) * (p : ℤ) * (v : ℤ) ≤ (p : ℤ) * ((v : ℤ) + 1) * (v : ℤ) := by
    exact_mod_cast hv
  have hsp : 2 * (s : ℤ) * ((v : ℤ) + 1) ≤ 2 * (p : ℤ) * ((v : ℤ) + 1) := by
    have hsp' : (s : ℤ) ≤ (p : ℤ) := by exact_mod_cast hs
    nlinarith
  have hring : (p : ℤ) * ((v + 1 : ℕ) : ℤ) * (((v + 1 : ℕ) : ℤ) + 1) -
      2 * (p : ℤ) * ((v : ℤ) + 1) = (p : ℤ) * ((v : ℤ) + 1) * (v : ℤ) := by
    push_cast; ring
  have hs_cast : 2 * (s : ℤ) * ((v + 1 : ℕ) : ℤ) = 2 * (s : ℤ) * ((v : ℤ) + 1) := by
    push_cast; ring
  have hleZ : ((p * v : ℕ) : ℤ) ≤ (quadExp p s ((v + 1 : ℕ) : ℤ) : ℤ) := by
    rw [Nat.cast_mul]
    linarith
  exact Nat.cast_le.mp hleZ

theorem coeff_X_pow_mul_prod_one_sub_eq {d e : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    (hs : ∀ r ∈ s, d < e + f r) :
    ((PowerSeries.X : PowerSeries ℤ) ^ e *
        ∏ r ∈ s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ f r)).coeff d =
      ((PowerSeries.X : PowerSeries ℤ) ^ e).coeff d := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hle : e ≤ d
  · rw [ite_eq_left hle]
    have hord : ∀ r ∈ s, ((d - e : ℕ) : ENat) < ((PowerSeries.X : PowerSeries ℤ) ^ f r).order := by
      intro r hr
      rw [PowerSeries.order_X_pow]
      exact_mod_cast (by have := hs r hr; omega : d - e < f r)
    have h1 := PowerSeries.coeff_mul_prod_one_sub_of_lt_order (d - e) s (1 : PowerSeries ℤ)
      (fun r => (PowerSeries.X : PowerSeries ℤ) ^ f r) hord
    rw [one_mul] at h1
    rw [h1, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    split_ifs <;> omega
  · rw [ite_eq_right hle, PowerSeries.coeff_X_pow, ite_eq_right (by omega)]

theorem coeff_qFact_mul_bilateral_rothe {p s M i : ℕ} (hp : 1 ≤ p) (hs : s ≤ p)
    (hi : i + 2 ≤ M) {T : PowerSeries ℤ}
    (hT : HasSum (fun m : ℤ => (PowerSeries.X ^ quadExp p s m : PowerSeries ℤ)) T) :
    (qFact ((PowerSeries.X : PowerSeries ℤ) ^ p) M *
        ((∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * (j + 1) - s))) *
          (∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (p * j + s))))).coeff i =
      T.coeff i := by
  have hM : 1 ≤ M := by omega
  rw [bilateral_rothe_finite hM hs, Finset.mul_sum, map_sum]
  have hterm : ∀ k ∈ Finset.range (2 * M + 1),
      (qFact ((PowerSeries.X : PowerSeries ℤ) ^ p) M *
          ((PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ)) *
            qBinom ((PowerSeries.X : PowerSeries ℤ) ^ p) (2 * M) k)).coeff i =
        ((PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ))).coeff i := by
    intro k hk
    have hkle : k ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrew :
        qFact ((PowerSeries.X : PowerSeries ℤ) ^ p) M *
            ((PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ)) *
              qBinom ((PowerSeries.X : PowerSeries ℤ) ^ p) (2 * M) k) =
          (((PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ)) *
              ∏ r ∈ Finset.Ico (min k (2 * M - k)) M,
                (1 - (PowerSeries.X : PowerSeries ℤ) ^ (p * (r + 1)))) *
            ∏ r ∈ Finset.Ico (max k (2 * M - k)) (2 * M),
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ (p * (r + 1)))) := by
      calc
        qFact ((PowerSeries.X : PowerSeries ℤ) ^ p) M *
              ((PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ)) *
                qBinom ((PowerSeries.X : PowerSeries ℤ) ^ p) (2 * M) k)
            = (PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ)) *
                (qFact ((PowerSeries.X : PowerSeries ℤ) ^ p) M *
                  qBinom ((PowerSeries.X : PowerSeries ℤ) ^ p) (2 * M) k) := by ring
        _ = (((PowerSeries.X : PowerSeries ℤ) ^ quadExp p s ((k : ℤ) - (M : ℤ)) *
                ∏ r ∈ Finset.Ico (min k (2 * M - k)) M,
                  (1 - (PowerSeries.X : PowerSeries ℤ) ^ (p * (r + 1)))) *
              ∏ r ∈ Finset.Ico (max k (2 * M - k)) (2 * M),
                (1 - (PowerSeries.X : PowerSeries ℤ) ^ (p * (r + 1)))) := by
              rw [qFact_N_mul_qBinom_two_mul hp hkle]
              simp only [← pow_mul, mul_assoc]
    rw [hrew]
    have hord2 : ∀ r ∈ Finset.Ico (max k (2 * M - k)) (2 * M),
        (i : ENat) < ((PowerSeries.X : PowerSeries ℤ) ^ (p * (r + 1))).order := by
      intro r hr
      rw [PowerSeries.order_X_pow]
      have hmax : M ≤ max k (2 * M - k) := by omega
      have hr1 : max k (2 * M - k) ≤ r := (Finset.mem_Ico.mp hr).1
      have hp1 : r + 1 ≤ p * (r + 1) := Nat.le_mul_of_pos_left (r + 1) hp
      exact_mod_cast (by omega : i < p * (r + 1))
    rw [PowerSeries.coeff_mul_prod_one_sub_of_lt_order i _ _ _ hord2]
    refine coeff_X_pow_mul_prod_one_sub_eq fun r hr => ?_
    obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp hr
    rcases lt_or_ge k M with hkM | hkM
    · have hmin : min k (2 * M - k) = k := min_eq_left (by omega)
      rw [hmin] at hr_lo
      set v : ℕ := M - 1 - k
      have hsub : (k : ℤ) - (M : ℤ) = -((v + 1 : ℕ) : ℤ) := by omega
      rw [hsub]
      have hq := quadExp_ge_mul_pred_of_neg (p := p) hs (v := v)
      have hvr : M ≤ v + (r + 1) := by omega
      have hpm : p * M ≤ p * v + p * (r + 1) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left p hvr
      have hMle : M ≤ p * M := Nat.le_mul_of_pos_left M hp
      omega
    · have hmin : min k (2 * M - k) = 2 * M - k := min_eq_right (by omega)
      rw [hmin] at hr_lo
      have hkgt : M < k := by omega
      set v : ℕ := k - M - 1
      have hsub : (k : ℤ) - (M : ℤ) = ((v + 1 : ℕ) : ℤ) := by omega
      rw [hsub]
      have hq := quadExp_ge_mul_pred_of_pos (p := p) hs (v := v)
      have hvr : M ≤ v + (r + 1) := by omega
      have hpm : p * M ≤ p * v + p * (r + 1) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left p hvr
      have hMle : M ≤ p * M := Nat.le_mul_of_pos_left M hp
      omega
  rw [Finset.sum_congr rfl hterm]
  have hT_c := coeff_of_hasSum_X_pow hT (d := i) (Finset.Icc (-(M : ℤ)) (M : ℤ)) fun m hm => by
    rw [Finset.mem_Icc]
    constructor
    · by_contra hlt
      set v : ℕ := (-m - 1).toNat
      have hm_eq : m = -((v + 1 : ℕ) : ℤ) := by omega
      have hvM : M ≤ v := by omega
      have hq := quadExp_ge_mul_pred_of_neg (p := p) hs (v := v)
      rw [← hm_eq] at hq
      have hpv : M ≤ p * v := le_trans hvM (Nat.le_mul_of_pos_left v hp)
      omega
    · by_contra hgt
      set v : ℕ := (m - 1).toNat
      have hm_eq : m = ((v + 1 : ℕ) : ℤ) := by omega
      have hvM : M ≤ v := by omega
      have hq := quadExp_ge_mul_pred_of_pos (p := p) hs (v := v)
      rw [← hm_eq] at hq
      have hpv : M ≤ p * v := le_trans hvM (Nat.le_mul_of_pos_left v hp)
      omega
  rw [hT_c]
  refine Finset.sum_bij (fun k _ => (k : ℤ) - (M : ℤ))
    (fun k hk => by
      have := Finset.mem_range.mp hk
      rw [Finset.mem_Icc]; omega)
    (fun k₁ _ k₂ _ h => by omega)
    (fun m hm => ?_)
    (fun k _ => rfl)
  rw [Finset.mem_Icc] at hm
  refine ⟨(m + (M : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩

theorem qFact_mul_prod_one_add {A : Type*} [CommRing A] (q : A) (K : ℕ) :
    qFact q K * (∏ j ∈ Finset.range K, (1 + q ^ (j + 1))) = qFact (q ^ 2) K := by
  unfold qFact
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, Nat.mul_comm 2 (j + 1), pow_mul]
  ring

theorem prod_one_add_odd_mul_qFact {A : Type*} [CommRing A] (q : A) (M : ℕ) :
    (∏ j ∈ Finset.range M, (1 + q ^ (2 * j + 1))) * (qFact q (2 * M) * qFact (q ^ 4) M) =
      qFact (q ^ 2) M * qFact (q ^ 2) (2 * M) := by
  unfold qFact
  rw [prod_range_two_mul (fun k => 1 - q ^ (k + 1)) M,
    prod_range_two_mul (fun k => 1 - (q ^ 2) ^ (k + 1)) M,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [← pow_mul]
  have h1 : (q ^ (2 * j + 1)) ^ 2 = q ^ (2 * (2 * j + 1)) := by
    rw [← pow_mul, Nat.mul_comm]
  have h2 : q ^ (4 * (j + 1)) = q ^ (2 * (2 * j + 1 + 1)) := by congr 1; omega
  calc
    (1 + q ^ (2 * j + 1)) *
          ((1 - q ^ (2 * j + 1)) * (1 - q ^ (2 * j + 1 + 1)) * (1 - q ^ (4 * (j + 1))))
        = (1 - q ^ (2 * j + 1 + 1)) *
            ((1 - (q ^ (2 * j + 1)) ^ 2) * (1 - q ^ (4 * (j + 1)))) := by ring
    _ = (1 - q ^ (2 * (j + 1))) *
          ((1 - q ^ (2 * (2 * j + 1))) * (1 - q ^ (2 * (2 * j + 1 + 1)))) := by
          rw [h1, h2, show 2 * j + 1 + 1 = 2 * (j + 1) by omega]

theorem prod_one_add_mod3_mul_qFact {A : Type*} [CommRing A] (q : A) (M : ℕ) :
    (∏ j ∈ Finset.range M, ((1 + q ^ (3 * j + 1)) * (1 + q ^ (3 * j + 2)))) *
        (qFact q (3 * M) * qFact (q ^ 6) M) =
      qFact (q ^ 3) M * qFact (q ^ 2) (3 * M) := by
  unfold qFact
  rw [prod_range_three_mul (fun k => 1 - q ^ (k + 1)) M,
    prod_range_three_mul (fun k => 1 - (q ^ 2) ^ (k + 1)) M,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [← pow_mul]
  have h1 : (q ^ (3 * j + 1)) ^ 2 = q ^ (2 * (3 * j + 1)) := by
    rw [← pow_mul, Nat.mul_comm]
  have h2 : (q ^ (3 * j + 2)) ^ 2 = q ^ (2 * (3 * j + 1 + 1)) := by
    rw [← pow_mul]; congr 1; omega
  have h3 : q ^ (6 * (j + 1)) = q ^ (2 * (3 * j + 2 + 1)) := by congr 1; omega
  calc
    (1 + q ^ (3 * j + 1)) * (1 + q ^ (3 * j + 2)) *
          ((1 - q ^ (3 * j + 1)) * (1 - q ^ (3 * j + 1 + 1)) *
            (1 - q ^ (3 * j + 2 + 1)) * (1 - q ^ (6 * (j + 1))))
        = (1 - q ^ (3 * j + 2 + 1)) *
            ((1 - (q ^ (3 * j + 1)) ^ 2) *
              (1 - (q ^ (3 * j + 1 + 1)) ^ 2) * (1 - q ^ (6 * (j + 1)))) := by
          rw [show 3 * j + 1 + 1 = 3 * j + 2 by omega]; ring
    _ = (1 - q ^ (3 * (j + 1))) *
          ((1 - q ^ (2 * (3 * j + 1))) * (1 - q ^ (2 * (3 * j + 1 + 1))) *
            (1 - q ^ (2 * (3 * j + 2 + 1)))) := by
          rw [show 3 * j + 1 + 1 = 3 * j + 2 by omega, h1, h2, h3,
            show 3 * j + 2 + 1 = 3 * (j + 1) by omega]

end Theta3Aux

theorem psiSeries_mul_qPochhammerInf_one :
    psiSeries * qPochhammerInf 1 = qPochhammerInf 2 ^ 2 := by
  have htwo_psi : HasSum (fun m : ℤ => (PowerSeries.X ^ Theta3Aux.quadExp 1 0 m : PowerSeries ℤ))
      (2 * psiSeries) := by
    obtain ⟨T, hT, _⟩ := existsUnique_hasSum_X_pow (Theta3Aux.quadExp 1 0)
      (fun d => Finset.Icc (-((d : ℤ) + 2)) ((d : ℤ) + 2)) fun m => by
        rw [Finset.mem_Icc]
        constructor
        · by_contra hlt
          set v : ℕ := (-m - 1).toNat
          have hm_eq : m = -((v + 1 : ℕ) : ℤ) := by omega
          have hq := Theta3Aux.quadExp_ge_mul_pred_of_neg (p := 1) (s := 0) (by omega) (v := v)
          rw [← hm_eq, Nat.one_mul] at hq; omega
        · by_contra hgt
          set v : ℕ := (m - 1).toNat
          have hm_eq : m = ((v + 1 : ℕ) : ℤ) := by omega
          have hq := Theta3Aux.quadExp_ge_mul_pred_of_pos (p := 1) (s := 0) (by omega) (v := v)
          rw [← hm_eq, Nat.one_mul] at hq; omega
    have hqn : ∀ n : ℕ, Theta3Aux.quadExp 1 0 (n : ℤ) = n * (n + 1) / 2 := by
      intro n; apply Nat.cast_injective (R := ℤ)
      have hq := Theta3Aux.two_mul_natCast_quadExp (p := 1) (s := 0) (by omega) (n : ℤ)
      obtain ⟨r, hr⟩ := Nat.even_mul_succ_self n
      have hdiv : n * (n + 1) / 2 = r := by omega
      rw [hdiv]; push_cast at hq ⊢
      have hrZ : (n : ℤ) * ((n : ℤ) + 1) = 2 * (r : ℤ) := by
        exact_mod_cast hr.trans (two_mul r).symm
      linarith
    have hqm : ∀ n : ℕ, Theta3Aux.quadExp 1 0 (-((n : ℤ) + 1)) = n * (n + 1) / 2 := by
      intro n; apply Nat.cast_injective (R := ℤ)
      have hq := Theta3Aux.two_mul_natCast_quadExp (p := 1) (s := 0) (by omega) (-((n : ℤ) + 1))
      obtain ⟨r, hr⟩ := Nat.even_mul_succ_self n
      have hdiv : n * (n + 1) / 2 = r := by omega
      rw [hdiv]; push_cast at hq ⊢
      have hrZ : (n : ℤ) * ((n : ℤ) + 1) = 2 * (r : ℤ) := by
        exact_mod_cast hr.trans (two_mul r).symm
      linarith
    have hpair : HasSum
        (fun n : ℕ =>
          (PowerSeries.X ^ Theta3Aux.quadExp 1 0 (n : ℤ) : PowerSeries ℤ) +
            (PowerSeries.X ^ Theta3Aux.quadExp 1 0 (-((n : ℤ) + 1)) : PowerSeries ℤ))
        (2 * psiSeries) := by
      rw [two_mul]
      refine (isPsiSeries_psiSeries.add isPsiSeries_psiSeries).congr_fun fun n => ?_
      rw [hqn n, hqm n]
    rwa [← hT.nat_add_neg_add_one.unique hpair]
  ext d
  set N := d + 1
  set M := N + 1
  have hfin :
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 1) M *
          ((∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (1 * (j + 1) - 0))) *
            (∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (1 * j + 0))))) *
        Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) N =
      2 * (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
        Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) N) := by
    simp only [pow_one, Nat.one_mul, Nat.sub_zero, Nat.add_zero]
    rw [show M = N + 1 from rfl,
      Finset.prod_range_succ' (fun j => 1 + (PowerSeries.X : PowerSeries ℤ) ^ j) N,
      pow_zero, one_add_one_eq_two]
    calc
      (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (N + 1) *
            ((∏ j ∈ Finset.range (N + 1), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (j + 1))) *
              ((∏ k ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (k + 1))) * 2))) *
          Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) N
          = 2 * ((Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (N + 1) *
                ∏ j ∈ Finset.range (N + 1), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (j + 1))) *
              (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) N *
                ∏ k ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (k + 1)))) := by
            ring
      _ = 2 * (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (N + 1) *
            Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) N) := by
            rw [Theta3Aux.qFact_mul_prod_one_add, Theta3Aux.qFact_mul_prod_one_add]
  have hc := congrArg (PowerSeries.coeff d) hfin
  have hlhs :
      ((Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 1) M *
          ((∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (1 * (j + 1) - 0))) *
            (∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (1 * j + 0))))) *
        Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) N).coeff d =
        (2 * psiSeries * qPochhammerInf 1).coeff d :=
    Theta3Aux.coeff_mul_eq_of_coeff_le_eq
      (fun i hi => Theta3Aux.coeff_qFact_mul_bilateral_rothe (by omega) (by omega)
        (by omega : i + 2 ≤ M) htwo_psi)
      (fun i hi => by
        simpa using Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (step := 1) (by omega)
          (by omega : i < N))
  have hrhs :
      (2 * (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) N)).coeff d =
        (2 * qPochhammerInf 2 ^ 2).coeff d := by
    rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, pow_two (qPochhammerInf 2)]
    congr 1
    exact Theta3Aux.coeff_mul_eq_of_coeff_le_eq
      (fun i hi => Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : i < M))
      (fun i hi => Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : i < N))
  have h2 := hlhs.symm.trans (hc.trans hrhs)
  rw [mul_assoc, show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul] at h2
  omega

theorem psiSeries_eq_qPochhammerInf :
    psiSeries = qPochhammerInf 2 ^ 2 * PowerSeries.invOfUnit (qPochhammerInf 1) 1 := by
  have hc : PowerSeries.constantCoeff (qPochhammerInf 1) = (1 : ℤˣ) :=
    constantCoeff_qPochhammerInf (by omega)
  calc
    psiSeries = psiSeries * (qPochhammerInf 1 * PowerSeries.invOfUnit (qPochhammerInf 1) 1) := by
      rw [PowerSeries.mul_invOfUnit _ 1 hc, mul_one]
    _ = (psiSeries * qPochhammerInf 1) * PowerSeries.invOfUnit (qPochhammerInf 1) 1 := by ring
    _ = qPochhammerInf 2 ^ 2 * PowerSeries.invOfUnit (qPochhammerInf 1) 1 := by
      rw [psiSeries_mul_qPochhammerInf_one]

theorem theta3Series_mul_qPochhammerInf :
    theta3Series * (qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2) = qPochhammerInf 2 ^ 5 := by
  have hT3 : HasSum (fun m : ℤ => (PowerSeries.X ^ Theta3Aux.quadExp 2 1 m : PowerSeries ℤ))
      theta3Series := by
    refine isTheta3Series_theta3Series.congr_fun fun m => ?_
    congr 1
    apply Nat.cast_injective (R := ℤ)
    have hq := Theta3Aux.two_mul_natCast_quadExp (p := 2) (s := 1) (by omega) m
    have habs : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    rw [habs]
    push_cast at hq
    linarith [show (2 : ℤ) * m * (m + 1) - 2 * 1 * m = 2 * m ^ 2 by ring]
  ext d
  set M := d + 2
  have hfin :
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
          ((∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * (j + 1) - 1))) *
            (∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1))))) *
        (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * M) *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) M) ^ 2 =
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
        (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M)) *
        (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * M) *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * M)) := by
    have hsame :
        ∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * (j + 1) - 1)) =
          ∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1)) := rfl
    rw [hsame]
    have hp := Theta3Aux.prod_one_add_odd_mul_qFact (PowerSeries.X : PowerSeries ℤ) M
    calc
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
            ((∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1))) *
              (∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1))))) *
          (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * M) *
            Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) M) ^ 2
          = Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
              ((∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1))) *
                (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * M) *
                  Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) M)) *
              ((∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1))) *
                (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * M) *
                  Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) M)) := by ring
      _ = (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
            (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
              Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M)) *
            (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * M) *
              Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * M)) := by
            rw [hp]; ring
  have hc := congrArg (PowerSeries.coeff d) hfin
  have h14 : ∀ i ≤ d,
      (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * M) *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) M).coeff i =
        (qPochhammerInf 1 * qPochhammerInf 4).coeff i := fun i hi =>
    Theta3Aux.coeff_mul_eq_of_coeff_le_eq
      (fun j hj => by
        simpa using Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (step := 1) (by omega)
          (by omega : j < 2 * M))
      (fun j hj => Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : j < M))
  have hq2M : ∀ i ≤ d,
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M).coeff i =
        (qPochhammerInf 2).coeff i := fun i hi =>
    Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : i < M)
  have hq2_2M : ∀ i ≤ d,
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * M)).coeff i =
        (qPochhammerInf 2).coeff i := fun i hi =>
    Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : i < 2 * M)
  have hlhs :
      ((Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
          ((∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * (j + 1) - 1))) *
            (∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j + 1))))) *
        (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * M) *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) M) ^ 2).coeff d =
        (theta3Series * (qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2)).coeff d := by
    rw [pow_two (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (2 * M) *
      Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 4) M),
      show qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2 =
        (qPochhammerInf 1 * qPochhammerInf 4) * (qPochhammerInf 1 * qPochhammerInf 4) by ring]
    exact Theta3Aux.coeff_mul_eq_of_coeff_le_eq
      (fun i hi => Theta3Aux.coeff_qFact_mul_bilateral_rothe (by omega) (by omega)
        (by omega : i + 2 ≤ M) hT3)
      (fun i hi => Theta3Aux.coeff_mul_eq_of_coeff_le_eq
        (fun j hj => h14 j (by omega)) (fun j hj => h14 j (by omega)))
  have hrhs :
      ((Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
          (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M *
            Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) M)) *
        (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * M) *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (2 * M))).coeff d =
        (qPochhammerInf 2 ^ 5).coeff d := by
    rw [show qPochhammerInf 2 ^ 5 =
      (qPochhammerInf 2 * (qPochhammerInf 2 * qPochhammerInf 2)) *
        (qPochhammerInf 2 * qPochhammerInf 2) by ring]
    exact Theta3Aux.coeff_mul_eq_of_coeff_le_eq
      (fun i hi => Theta3Aux.coeff_mul_eq_of_coeff_le_eq (fun j hj => hq2M j (by omega))
        (fun j hj => Theta3Aux.coeff_mul_eq_of_coeff_le_eq
          (fun k hk => hq2M k (by omega)) (fun k hk => hq2M k (by omega))))
      (fun i hi => Theta3Aux.coeff_mul_eq_of_coeff_le_eq
        (fun j hj => hq2_2M j (by omega)) (fun j hj => hq2_2M j (by omega)))
  exact hlhs.symm.trans (hc.trans hrhs)

theorem theta3Series_eq_qPochhammerInf :
    theta3Series =
      qPochhammerInf 2 ^ 5 *
        PowerSeries.invOfUnit (qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2) 1 := by
  have hc : PowerSeries.constantCoeff (qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2) =
      ((1 : ℤˣ) : ℤ) := by
    rw [map_mul, map_pow, map_pow, constantCoeff_qPochhammerInf (by omega),
      constantCoeff_qPochhammerInf (by omega)]
    rfl
  calc
    theta3Series = theta3Series *
        ((qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2) *
          PowerSeries.invOfUnit (qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2) 1) := by
      rw [PowerSeries.mul_invOfUnit _ 1 hc, mul_one]
    _ = (theta3Series * (qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2)) *
          PowerSeries.invOfUnit (qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2) 1 := by ring
    _ = qPochhammerInf 2 ^ 5 *
          PowerSeries.invOfUnit (qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2) 1 := by
      rw [theta3Series_mul_qPochhammerInf]

theorem theta3Series_mul_psiOblSeries : theta3Series * psiOblSeries = psiSeries ^ 2 := by
  have hexp := congrArg (PowerSeries.expand 2 (Nat.succ_ne_zero 1)) psiSeries_mul_qPochhammerInf_one
  rw [map_mul, map_pow,
    expand_qPochhammerInf (Nat.succ_ne_zero 1) (step := 1) (by omega),
    expand_qPochhammerInf (Nat.succ_ne_zero 1) (step := 2) (by omega)] at hexp
  change psiOblSeries * qPochhammerInf 2 = qPochhammerInf 4 ^ 2 at hexp
  have hne : qPochhammerInf 1 ^ 2 * qPochhammerInf 2 * qPochhammerInf 4 ^ 2 ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (qPochhammerInf_ne_zero (by omega)))
        (qPochhammerInf_ne_zero (by omega)))
      (pow_ne_zero 2 (qPochhammerInf_ne_zero (by omega)))
  apply mul_right_cancel₀ hne
  calc
    theta3Series * psiOblSeries * (qPochhammerInf 1 ^ 2 * qPochhammerInf 2 * qPochhammerInf 4 ^ 2)
        = (theta3Series * (qPochhammerInf 1 ^ 2 * qPochhammerInf 4 ^ 2)) *
            (psiOblSeries * qPochhammerInf 2) := by ring
    _ = qPochhammerInf 2 ^ 5 * qPochhammerInf 4 ^ 2 := by
          rw [theta3Series_mul_qPochhammerInf, hexp]
    _ = (psiSeries * qPochhammerInf 1) ^ 2 * qPochhammerInf 2 * qPochhammerInf 4 ^ 2 := by
          rw [psiSeries_mul_qPochhammerInf_one]; ring
    _ = psiSeries ^ 2 * (qPochhammerInf 1 ^ 2 * qPochhammerInf 2 * qPochhammerInf 4 ^ 2) := by
          ring

theorem A0Series_mul_qPochhammerInf :
    A0Series * (qPochhammerInf 1 * qPochhammerInf 6) = qPochhammerInf 2 * qPochhammerInf 3 ^ 2 := by
  have hA0 : HasSum (fun m : ℤ => (PowerSeries.X ^ Theta3Aux.quadExp 3 2 m : PowerSeries ℤ))
      A0Series := by
    refine isA0Series_A0Series.congr_fun fun m => ?_
    congr 1
    apply Nat.cast_injective (R := ℤ)
    have hq := Theta3Aux.two_mul_natCast_quadExp (p := 3) (s := 2) (by omega) m
    have hp := two_mul_natCast_pentagonal m
    push_cast at hq
    linarith [show (3 : ℤ) * m * (m + 1) - 2 * 2 * m = m * (3 * m - 1) by ring]
  ext d
  set M := d + 2
  have hfin :
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 3) M *
          ((∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (j + 1) - 2))) *
            (∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * j + 2))))) *
        (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (3 * M) *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 6) M) =
      Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (3 * M) *
        (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 3) M *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 3) M) := by
    have hsame :
        (∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (j + 1) - 2))) *
            (∏ j ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * j + 2))) =
          ∏ j ∈ Finset.range M,
            ((1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * j + 1)) *
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * j + 2))) :=
      (Finset.prod_mul_distrib).symm
    rw [hsame, mul_assoc, Theta3Aux.prod_one_add_mod3_mul_qFact]
    ring
  have hc := congrArg (PowerSeries.coeff d) hfin
  have hlhs :
      ((Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 3) M *
          ((∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (j + 1) - 2))) *
            (∏ j ∈ Finset.range M,
              (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * j + 2))))) *
        (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) (3 * M) *
          Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 6) M)).coeff d =
        (A0Series * (qPochhammerInf 1 * qPochhammerInf 6)).coeff d :=
    Theta3Aux.coeff_mul_eq_of_coeff_le_eq
      (fun i hi => Theta3Aux.coeff_qFact_mul_bilateral_rothe (by omega) (by omega)
        (by omega : i + 2 ≤ M) hA0)
      (fun i hi => Theta3Aux.coeff_mul_eq_of_coeff_le_eq
        (fun j hj => by
          simpa using Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (step := 1) (by omega)
            (by omega : j < 3 * M))
        (fun j hj => Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : j < M)))
  have hrhs :
      (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 2) (3 * M) *
          (Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 3) M *
            Theta3Aux.qFact ((PowerSeries.X : PowerSeries ℤ) ^ 3) M)).coeff d =
        (qPochhammerInf 2 * qPochhammerInf 3 ^ 2).coeff d := by
    rw [pow_two (qPochhammerInf 3)]
    exact Theta3Aux.coeff_mul_eq_of_coeff_le_eq
      (fun i hi => Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : i < 3 * M))
      (fun i hi => Theta3Aux.coeff_mul_eq_of_coeff_le_eq
        (fun j hj => Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : j < M))
        (fun j hj => Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : j < M)))
  exact hlhs.symm.trans (hc.trans hrhs)

theorem A0Series_eq_qPochhammerInf :
    A0Series =
      qPochhammerInf 2 * qPochhammerInf 3 ^ 2 *
        PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 6) 1 := by
  have hc : PowerSeries.constantCoeff (qPochhammerInf 1 * qPochhammerInf 6) = (1 : ℤˣ) := by
    rw [map_mul, constantCoeff_qPochhammerInf (by omega), constantCoeff_qPochhammerInf (by omega),
      mul_one]
    rfl
  calc
    A0Series = A0Series *
        ((qPochhammerInf 1 * qPochhammerInf 6) *
          PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 6) 1) := by
      rw [PowerSeries.mul_invOfUnit _ 1 hc, mul_one]
    _ = (A0Series * (qPochhammerInf 1 * qPochhammerInf 6)) *
          PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 6) 1 := by ring
    _ = qPochhammerInf 2 * qPochhammerInf 3 ^ 2 *
          PowerSeries.invOfUnit (qPochhammerInf 1 * qPochhammerInf 6) 1 := by
      rw [A0Series_mul_qPochhammerInf]

/-! ### 5. `EisensteinInt` `rescale` Norm and Ramanujan's Cubic `ψ`-Norm Identity -/

/-- Eisenstein integers `ℤ[ω]` represented on `ℤ × ℤ` as `re + im * ω` with `ω^2 = -1 - ω`. -/
@[ext]
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg EisensteinInt := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub EisensteinInt := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩⟩
instance : NatCast EisensteinInt := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast EisensteinInt := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_re : (0 : EisensteinInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : EisensteinInt).im = 0 := rfl
@[simp] theorem one_re : (1 : EisensteinInt).re = 1 := rfl
@[simp] theorem one_im : (1 : EisensteinInt).im = 0 := rfl
@[simp] theorem add_re (z w : EisensteinInt) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : EisensteinInt) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : EisensteinInt) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : EisensteinInt) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : EisensteinInt) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : EisensteinInt) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : EisensteinInt) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : EisensteinInt) :
    (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl
@[simp] theorem natCast_re (n : ℕ) : (n : EisensteinInt).re = n := rfl
@[simp] theorem natCast_im (n : ℕ) : (n : EisensteinInt).im = 0 := rfl
@[simp] theorem intCast_re (n : ℤ) : (n : EisensteinInt).re = n := rfl
@[simp] theorem intCast_im (n : ℤ) : (n : EisensteinInt).im = 0 := rfl

instance : CommRing EisensteinInt where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg_add_cancel a := by ext <;> simp
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  add_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow := npowRec
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> rfl
  intCast_negSucc n := by ext <;> simp; omega

def omega : EisensteinInt := ⟨0, 1⟩
def omegaSq : EisensteinInt := ⟨-1, -1⟩

theorem omega_sq : omega ^ 2 = omegaSq := by
  rw [sq]; ext <;> decide

theorem omega_cube : omega ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, omega_sq]
  ext <;> decide

theorem omegaSq_sq : omegaSq ^ 2 = omega := by
  rw [sq]; ext <;> decide

theorem omegaSq_cube : omegaSq ^ 3 = 1 := by
  rw [← omega_sq, ← pow_mul, Nat.mul_comm, pow_mul, omega_cube, one_pow]

theorem omega_mul_omegaSq : omega * omegaSq = 1 := by
  ext <;> decide

theorem one_add_omega_add_omegaSq : 1 + omega + omegaSq = 0 := by
  ext <;> decide

end EisensteinInt

namespace Theta3Aux

noncomputable abbrev toEisPS : PowerSeries ℤ →+* PowerSeries EisensteinInt :=
  PowerSeries.map (Int.castRingHom EisensteinInt)

theorem toEisPS_injective : Function.Injective toEisPS := by
  refine PowerSeries.map_injective _ fun x y h => ?_
  have hre := congrArg EisensteinInt.re h
  simpa using hre

noncomputable def eisNorm3 (f : PowerSeries EisensteinInt) : PowerSeries EisensteinInt :=
  f * PowerSeries.rescale EisensteinInt.omega f * PowerSeries.rescale EisensteinInt.omegaSq f

theorem eisNorm3_mul (f g : PowerSeries EisensteinInt) :
    eisNorm3 (f * g) = eisNorm3 f * eisNorm3 g := by
  unfold eisNorm3; simp only [map_mul]; ring

theorem eisNorm3_pow (f : PowerSeries EisensteinInt) (k : ℕ) :
    eisNorm3 (f ^ k) = eisNorm3 f ^ k := by
  induction k with
  | zero => unfold eisNorm3; simp
  | succ k ih => rw [pow_succ, eisNorm3_mul, ih, pow_succ]

theorem rescale_expand_of_pow_eq_one {R : Type*} [CommRing R] {r : R} {p : ℕ} (hp : p ≠ 0)
    (hr : r ^ p = 1) (f : PowerSeries R) :
    PowerSeries.rescale r (PowerSeries.expand p hp f) = PowerSeries.expand p hp f := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand p hp]
  by_cases hdvd : p ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [ite_eq_left ⟨k, rfl⟩, pow_mul, hr, one_pow, one_mul]
  · rw [ite_eq_right hdvd, mul_zero]

theorem rescale_expand_two {R : Type*} [CommRing R] (r : R) (f : PowerSeries R) :
    PowerSeries.rescale r (PowerSeries.expand 2 (Nat.succ_ne_zero 1) f) =
      PowerSeries.expand 2 (Nat.succ_ne_zero 1) (PowerSeries.rescale (r ^ 2) f) := by
  set h2 := Nat.succ_ne_zero 1
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand 2 h2, PowerSeries.coeff_expand 2 h2]
  by_cases hdvd : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left ⟨k, rfl⟩,
      Nat.mul_div_cancel_left _ (Nat.succ_pos 1), PowerSeries.coeff_rescale, pow_mul]
  · rw [ite_eq_right hdvd, ite_eq_right hdvd, mul_zero]

theorem expand_two_eisNorm3 (f : PowerSeries EisensteinInt) :
    PowerSeries.expand 2 (Nat.succ_ne_zero 1) (eisNorm3 f) =
      eisNorm3 (PowerSeries.expand 2 (Nat.succ_ne_zero 1) f) := by
  unfold eisNorm3
  rw [rescale_expand_two, rescale_expand_two, EisensteinInt.omega_sq, EisensteinInt.omegaSq_sq]
  simp only [map_mul]
  ring

theorem coeff_rescale_eq_of_coeff_le_eq {R : Type*} [CommRing R] (r : R) {f g : PowerSeries R}
    {d : ℕ} (h : ∀ i ≤ d, f.coeff i = g.coeff i) :
    (PowerSeries.rescale r f).coeff d = (PowerSeries.rescale r g).coeff d := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, h d le_rfl]

theorem coeff_eisNorm3_eq_of_coeff_le_eq {f g : PowerSeries EisensteinInt} {d : ℕ}
    (h : ∀ i ≤ d, f.coeff i = g.coeff i) :
    (eisNorm3 f).coeff d = (eisNorm3 g).coeff d :=
  coeff_mul_eq_of_coeff_le_eq
    (fun i hi => coeff_mul_eq_of_coeff_le_eq (fun j hj => h j (by omega))
      (fun j hj => coeff_rescale_eq_of_coeff_le_eq _ fun k hk => h k (by omega)))
    (fun i hi => coeff_rescale_eq_of_coeff_le_eq _ fun j hj => h j (by omega))

theorem cubic_factor_sum (u v : PowerSeries EisensteinInt) :
    (u + v) * (u + PowerSeries.C EisensteinInt.omega * v) *
        (u + PowerSeries.C EisensteinInt.omegaSq * v) =
      u ^ 3 + v ^ 3 := by
  have hsum : (1 : PowerSeries EisensteinInt) + PowerSeries.C EisensteinInt.omega +
      PowerSeries.C EisensteinInt.omegaSq = 0 := by
    rw [← map_one PowerSeries.C, ← map_add, ← map_add,
      EisensteinInt.one_add_omega_add_omegaSq, map_zero]
  have hmul : PowerSeries.C EisensteinInt.omega * PowerSeries.C EisensteinInt.omegaSq = 1 := by
    rw [← map_mul, EisensteinInt.omega_mul_omegaSq, map_one]
  calc
    (u + v) * (u + PowerSeries.C EisensteinInt.omega * v) *
          (u + PowerSeries.C EisensteinInt.omegaSq * v)
        = u ^ 3 +
            (1 + PowerSeries.C EisensteinInt.omega + PowerSeries.C EisensteinInt.omegaSq) *
              u ^ 2 * v +
            (1 + PowerSeries.C EisensteinInt.omega + PowerSeries.C EisensteinInt.omegaSq) *
              u * v ^ 2 +
            (PowerSeries.C EisensteinInt.omega * PowerSeries.C EisensteinInt.omegaSq) * v ^ 3 -
            (1 - PowerSeries.C EisensteinInt.omega * PowerSeries.C EisensteinInt.omegaSq) *
              u * v ^ 2 := by ring
    _ = u ^ 3 + v ^ 3 := by rw [hsum, hmul]; ring

theorem rescale_one_sub_X_pow {R : Type*} [CommRing R] (r : R) (m : ℕ) :
    PowerSeries.rescale r (1 - (PowerSeries.X : PowerSeries R) ^ m) =
      1 - PowerSeries.C (r ^ m) * (PowerSeries.X : PowerSeries R) ^ m := by
  rw [map_sub, map_one, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow]

theorem eisNorm3_one_sub_X_pow_mod3_one (j : ℕ) :
    eisNorm3 (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 1)) =
      1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (3 * j + 1)) := by
  have hw : EisensteinInt.omega ^ (3 * j + 1) = EisensteinInt.omega := by
    rw [pow_add, pow_mul, EisensteinInt.omega_cube, one_pow, one_mul, pow_one]
  have hw2 : EisensteinInt.omegaSq ^ (3 * j + 1) = EisensteinInt.omegaSq := by
    rw [pow_add, pow_mul, EisensteinInt.omegaSq_cube, one_pow, one_mul, pow_one]
  unfold eisNorm3
  rw [rescale_one_sub_X_pow, rescale_one_sub_X_pow, hw, hw2]
  have h := cubic_factor_sum 1 (-(PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 1))
  simp only [mul_neg, ← sub_eq_add_neg, one_pow] at h
  rw [h, neg_pow, show (-1 : PowerSeries EisensteinInt) ^ 3 = -1 by ring, neg_one_mul,
    ← sub_eq_add_neg, ← pow_mul, Nat.mul_comm]

theorem eisNorm3_one_sub_X_pow_mod3_two (j : ℕ) :
    eisNorm3 (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) =
      1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (3 * j + 2)) := by
  have hw : EisensteinInt.omega ^ (3 * j + 2) = EisensteinInt.omegaSq := by
    rw [pow_add, pow_mul, EisensteinInt.omega_cube, one_pow, one_mul, EisensteinInt.omega_sq]
  have hw2 : EisensteinInt.omegaSq ^ (3 * j + 2) = EisensteinInt.omega := by
    rw [pow_add, pow_mul, EisensteinInt.omegaSq_cube, one_pow, one_mul, EisensteinInt.omegaSq_sq]
  unfold eisNorm3
  rw [rescale_one_sub_X_pow, rescale_one_sub_X_pow, hw, hw2]
  have h := cubic_factor_sum 1 (-(PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2))
  simp only [mul_neg, ← sub_eq_add_neg, one_pow] at h
  have hcomm :
      (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) *
          (1 - PowerSeries.C EisensteinInt.omegaSq *
            (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) *
          (1 - PowerSeries.C EisensteinInt.omega *
            (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) =
        (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) *
          (1 - PowerSeries.C EisensteinInt.omega *
            (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) *
          (1 - PowerSeries.C EisensteinInt.omegaSq *
            (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) := by ring
  rw [hcomm, h, neg_pow, show (-1 : PowerSeries EisensteinInt) ^ 3 = -1 by ring, neg_one_mul,
    ← sub_eq_add_neg, ← pow_mul, Nat.mul_comm]

theorem eisNorm3_one_sub_X_pow_mod3_zero (j : ℕ) :
    eisNorm3 (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1))) =
      (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1))) ^ 3 := by
  have hw : EisensteinInt.omega ^ (3 * (j + 1)) = 1 := by
    rw [pow_mul, EisensteinInt.omega_cube, one_pow]
  have hw2 : EisensteinInt.omegaSq ^ (3 * (j + 1)) = 1 := by
    rw [pow_mul, EisensteinInt.omegaSq_cube, one_pow]
  unfold eisNorm3
  rw [rescale_one_sub_X_pow, rescale_one_sub_X_pow, hw, hw2, map_one, one_mul]
  ring

theorem eisNorm3_qPochhammerInf_one :
    eisNorm3 (toEisPS (qPochhammerInf 1)) * toEisPS (qPochhammerInf 9) =
      toEisPS (qPochhammerInf 3 ^ 4) := by
  ext1 d
  set N := d + 1
  have hfin :
      eisNorm3 (qFact (PowerSeries.X : PowerSeries EisensteinInt) (3 * N)) *
          qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 9) N =
        qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) (3 * N) *
          qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) N ^ 3 := by
    have hnorm :
        eisNorm3 (qFact (PowerSeries.X : PowerSeries EisensteinInt) (3 * N)) =
          ∏ j ∈ Finset.range N,
            ((1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (3 * j + 1))) *
              (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (3 * j + 2))) *
              (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1))) ^ 3) := by
      unfold qFact
      rw [prod_range_three_mul (fun k => 1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (k + 1)) N]
      unfold eisNorm3
      simp only [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hm1 := eisNorm3_one_sub_X_pow_mod3_one j
      have hm2 := eisNorm3_one_sub_X_pow_mod3_two j
      have hm3 := eisNorm3_one_sub_X_pow_mod3_zero j
      unfold eisNorm3 at hm1 hm2 hm3
      simp only [map_mul, show 3 * j + 1 + 1 = 3 * j + 2 from rfl,
        show 3 * j + 2 + 1 = 3 * (j + 1) by omega]
      calc
        (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 1)) *
              (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) *
              (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1))) *
            (PowerSeries.rescale EisensteinInt.omega
                (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 1)) *
              PowerSeries.rescale EisensteinInt.omega
                (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) *
              PowerSeries.rescale EisensteinInt.omega
                (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1)))) *
            (PowerSeries.rescale EisensteinInt.omegaSq
                (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 1)) *
              PowerSeries.rescale EisensteinInt.omegaSq
                (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) *
              PowerSeries.rescale EisensteinInt.omegaSq
                (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1))))
            = ((1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 1)) *
                PowerSeries.rescale EisensteinInt.omega
                  (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 1)) *
                PowerSeries.rescale EisensteinInt.omegaSq
                  (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 1))) *
              ((1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) *
                PowerSeries.rescale EisensteinInt.omega
                  (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2)) *
                PowerSeries.rescale EisensteinInt.omegaSq
                  (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * j + 2))) *
              ((1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1))) *
                PowerSeries.rescale EisensteinInt.omega
                  (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1))) *
                PowerSeries.rescale EisensteinInt.omegaSq
                  (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1)))) := by ring
        _ = (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (3 * j + 1))) *
              (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (3 * j + 2))) *
              (1 - (PowerSeries.X : PowerSeries EisensteinInt) ^ (3 * (j + 1))) ^ 3 := by
              rw [hm1, hm2, hm3]
    rw [hnorm]
    unfold qFact
    rw [prod_range_three_mul
      (fun k => 1 - ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) ^ (k + 1)) N,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [← pow_mul, show 3 * j + 1 + 1 = 3 * j + 2 from rfl,
      show 9 * (j + 1) = 3 * (3 * j + 2 + 1) by omega]
    ring
  have hmap_qFact : ∀ (s K : ℕ),
      qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ s) K =
        toEisPS (qFact ((PowerSeries.X : PowerSeries ℤ) ^ s) K) := by
    intro s K
    simp [qFact, toEisPS, map_prod]
  have h1 : ∀ i ≤ d,
      (qFact (PowerSeries.X : PowerSeries EisensteinInt) (3 * N)).coeff i =
        (toEisPS (qPochhammerInf 1)).coeff i := by
    intro i hi
    have hm := hmap_qFact 1 (3 * N)
    simp only [pow_one] at hm
    rw [hm, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact congrArg (Int.castRingHom EisensteinInt) (by
      simpa using coeff_qFact_X_pow_eq_qPochhammerInf (step := 1) (by omega)
        (by omega : i < 3 * N))
  have h9 : ∀ i ≤ d,
      (qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 9) N).coeff i =
        (toEisPS (qPochhammerInf 9)).coeff i := by
    intro i hi
    rw [hmap_qFact, PowerSeries.coeff_map, PowerSeries.coeff_map,
      coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : i < N)]
  have h3_3N : ∀ i ≤ d,
      (qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) (3 * N)).coeff i =
        (toEisPS (qPochhammerInf 3)).coeff i := by
    intro i hi
    rw [hmap_qFact, PowerSeries.coeff_map, PowerSeries.coeff_map,
      coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : i < 3 * N)]
  have h3_N : ∀ i ≤ d,
      (qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) N).coeff i =
        (toEisPS (qPochhammerInf 3)).coeff i := by
    intro i hi
    rw [hmap_qFact, PowerSeries.coeff_map, PowerSeries.coeff_map,
      coeff_qFact_X_pow_eq_qPochhammerInf (by omega) (by omega : i < N)]
  have hc := congrArg (PowerSeries.coeff d) hfin
  have hlhs :
      (eisNorm3 (qFact (PowerSeries.X : PowerSeries EisensteinInt) (3 * N)) *
          qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 9) N).coeff d =
        (eisNorm3 (toEisPS (qPochhammerInf 1)) * toEisPS (qPochhammerInf 9)).coeff d :=
    coeff_mul_eq_of_coeff_le_eq
      (fun i hi => coeff_eisNorm3_eq_of_coeff_le_eq fun j hj => h1 j (by omega))
      h9
  have hrhs :
      (qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) (3 * N) *
          qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) N ^ 3).coeff d =
        (toEisPS (qPochhammerInf 3 ^ 4)).coeff d := by
    rw [map_pow, show qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) N ^ 3 =
      qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) N *
        (qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) N *
          qFact ((PowerSeries.X : PowerSeries EisensteinInt) ^ 3) N) by ring,
      show toEisPS (qPochhammerInf 3) ^ 4 =
        toEisPS (qPochhammerInf 3) *
          (toEisPS (qPochhammerInf 3) *
            (toEisPS (qPochhammerInf 3) * toEisPS (qPochhammerInf 3))) by ring]
    exact coeff_mul_eq_of_coeff_le_eq h3_3N fun i hi =>
      coeff_mul_eq_of_coeff_le_eq (fun j hj => h3_N j (by omega)) fun j hj =>
        coeff_mul_eq_of_coeff_le_eq
          (fun k hk => h3_N k (by omega)) (fun k hk => h3_N k (by omega))
  exact hlhs.symm.trans (hc.trans hrhs)

theorem eisNorm3_qPochhammerInf_two :
    eisNorm3 (toEisPS (qPochhammerInf 2)) * toEisPS (qPochhammerInf 18) =
      toEisPS (qPochhammerInf 6 ^ 4) := by
  have h2 := Nat.succ_ne_zero 1
  have h := congrArg (PowerSeries.expand 2 h2) eisNorm3_qPochhammerInf_one
  rw [map_mul, expand_two_eisNorm3, ← PowerSeries.map_expand, ← PowerSeries.map_expand,
    ← PowerSeries.map_expand,
    expand_qPochhammerInf h2 (step := 1) (by omega),
    expand_qPochhammerInf h2 (step := 9) (by omega),
    map_pow, expand_qPochhammerInf h2 (step := 3) (by omega)] at h
  exact h

theorem eisNorm3_psiSeries :
    eisNorm3 (toEisPS psiSeries) =
      toEisPS
        (PowerSeries.expand 3 (Nat.succ_ne_zero 2)
          (A0Series ^ 3 +
            PowerSeries.X * PowerSeries.expand 3 (Nat.succ_ne_zero 2) psiSeries ^ 3)) := by
  set h3 := Nat.succ_ne_zero 2
  set U : PowerSeries EisensteinInt := PowerSeries.expand 3 h3 (toEisPS A0Series)
  set W : PowerSeries EisensteinInt :=
    PowerSeries.expand 3 h3 (toEisPS (PowerSeries.expand 3 h3 psiSeries))
  have hpsiE : toEisPS psiSeries = U + PowerSeries.X * W := by
    have ht := congrArg toEisPS psiSeries_eq_trisection
    have h9 : PowerSeries.expand 9 (Nat.succ_ne_zero 8) psiSeries =
        PowerSeries.expand 3 h3 (PowerSeries.expand 3 h3 psiSeries) :=
      PowerSeries.expand_mul 3 h3 3 h3 psiSeries
    rw [h9] at ht
    simpa [U, W, toEisPS, PowerSeries.map_expand] using ht
  have hUw : PowerSeries.rescale EisensteinInt.omega U = U :=
    rescale_expand_of_pow_eq_one h3 EisensteinInt.omega_cube _
  have hWw : PowerSeries.rescale EisensteinInt.omega W = W :=
    rescale_expand_of_pow_eq_one h3 EisensteinInt.omega_cube _
  have hUw2 : PowerSeries.rescale EisensteinInt.omegaSq U = U :=
    rescale_expand_of_pow_eq_one h3 EisensteinInt.omegaSq_cube _
  have hWw2 : PowerSeries.rescale EisensteinInt.omegaSq W = W :=
    rescale_expand_of_pow_eq_one h3 EisensteinInt.omegaSq_cube _
  have hr1 : PowerSeries.rescale EisensteinInt.omega (U + PowerSeries.X * W) =
      U + PowerSeries.C EisensteinInt.omega * (PowerSeries.X * W) := by
    rw [map_add, map_mul, hUw, hWw, PowerSeries.rescale_X, mul_assoc]
  have hr2 : PowerSeries.rescale EisensteinInt.omegaSq (U + PowerSeries.X * W) =
      U + PowerSeries.C EisensteinInt.omegaSq * (PowerSeries.X * W) := by
    rw [map_add, map_mul, hUw2, hWw2, PowerSeries.rescale_X, mul_assoc]
  unfold eisNorm3
  rw [hpsiE, hr1, hr2, cubic_factor_sum U (PowerSeries.X * W)]
  simp only [U, W, toEisPS, PowerSeries.map_expand, map_add, map_mul, map_pow,
    PowerSeries.expand_X, PowerSeries.map_X, mul_pow]

end Theta3Aux

/-- Ramanujan's cubic `ψ`-norm identity in `ℤ⟦X⟧`:
`(A_0(X)^3 + X * ψ(X^3)^3) * ψ(X^3) = ψ(X)^4`. -/
theorem cubic_psi_norm :
    (A0Series ^ 3 + PowerSeries.X * PowerSeries.expand 3 (Nat.succ_ne_zero 2) psiSeries ^ 3) *
        PowerSeries.expand 3 (Nat.succ_ne_zero 2) psiSeries =
      psiSeries ^ 4 := by
  set h3 := Nat.succ_ne_zero 2
  set S : PowerSeries ℤ :=
    A0Series ^ 3 + PowerSeries.X * PowerSeries.expand 3 h3 psiSeries ^ 3
  have hnorm_eq :
      PowerSeries.expand 3 h3 S * qPochhammerInf 3 ^ 4 * qPochhammerInf 18 ^ 2 =
        qPochhammerInf 6 ^ 8 * qPochhammerInf 9 := by
    apply Theta3Aux.toEisPS_injective
    have hp1 := congrArg Theta3Aux.eisNorm3 (congrArg Theta3Aux.toEisPS psiSeries_mul_qPochhammerInf_one)
    rw [map_mul, map_pow, Theta3Aux.eisNorm3_mul, Theta3Aux.eisNorm3_pow,
      Theta3Aux.eisNorm3_psiSeries] at hp1
    simp only [map_mul, map_pow]
    calc
      Theta3Aux.toEisPS (PowerSeries.expand 3 h3 S) *
            Theta3Aux.toEisPS (qPochhammerInf 3) ^ 4 *
            Theta3Aux.toEisPS (qPochhammerInf 18) ^ 2
          = Theta3Aux.toEisPS (PowerSeries.expand 3 h3 S) *
              Theta3Aux.toEisPS (qPochhammerInf 3 ^ 4) *
              Theta3Aux.toEisPS (qPochhammerInf 18) ^ 2 := by rw [map_pow]
      _ = Theta3Aux.toEisPS (PowerSeries.expand 3 h3 S) *
            (Theta3Aux.eisNorm3 (Theta3Aux.toEisPS (qPochhammerInf 1)) *
              Theta3Aux.toEisPS (qPochhammerInf 9)) *
            Theta3Aux.toEisPS (qPochhammerInf 18) ^ 2 := by
          rw [← Theta3Aux.eisNorm3_qPochhammerInf_one]
      _ = (Theta3Aux.toEisPS (PowerSeries.expand 3 h3 S) *
            Theta3Aux.eisNorm3 (Theta3Aux.toEisPS (qPochhammerInf 1))) *
            Theta3Aux.toEisPS (qPochhammerInf 18) ^ 2 *
            Theta3Aux.toEisPS (qPochhammerInf 9) := by ring
      _ = (Theta3Aux.eisNorm3 (Theta3Aux.toEisPS (qPochhammerInf 2)) *
            Theta3Aux.toEisPS (qPochhammerInf 18)) ^ 2 *
            Theta3Aux.toEisPS (qPochhammerInf 9) := by rw [hp1]; ring
      _ = Theta3Aux.toEisPS (qPochhammerInf 6 ^ 4) ^ 2 *
            Theta3Aux.toEisPS (qPochhammerInf 9) := by
          rw [Theta3Aux.eisNorm3_qPochhammerInf_two]
      _ = Theta3Aux.toEisPS (qPochhammerInf 6) ^ 8 *
            Theta3Aux.toEisPS (qPochhammerInf 9) := by rw [map_pow]; ring
  have hstrip : S * qPochhammerInf 1 ^ 4 * qPochhammerInf 6 ^ 2 =
      qPochhammerInf 2 ^ 8 * qPochhammerInf 3 := by
    apply expand_injective 3 h3
    simpa only [map_mul, map_pow,
      expand_qPochhammerInf h3 (step := 1) (by omega),
      expand_qPochhammerInf h3 (step := 6) (by omega),
      expand_qPochhammerInf h3 (step := 2) (by omega),
      expand_qPochhammerInf h3 (step := 3) (by omega)] using hnorm_eq
  have hpsi3 : PowerSeries.expand 3 h3 psiSeries * qPochhammerInf 3 = qPochhammerInf 6 ^ 2 := by
    have h := congrArg (PowerSeries.expand 3 h3) psiSeries_mul_qPochhammerInf_one
    simpa only [map_mul, map_pow,
      expand_qPochhammerInf h3 (step := 1) (by omega),
      expand_qPochhammerInf h3 (step := 2) (by omega)] using h
  have hne : qPochhammerInf 1 ^ 4 * qPochhammerInf 3 * qPochhammerInf 6 ^ 2 ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (pow_ne_zero 4 (qPochhammerInf_ne_zero (by omega)))
        (qPochhammerInf_ne_zero (by omega)))
      (pow_ne_zero 2 (qPochhammerInf_ne_zero (by omega)))
  apply mul_right_cancel₀ hne
  calc
    S * PowerSeries.expand 3 h3 psiSeries *
          (qPochhammerInf 1 ^ 4 * qPochhammerInf 3 * qPochhammerInf 6 ^ 2)
        = (S * qPochhammerInf 1 ^ 4 * qPochhammerInf 6 ^ 2) *
            (PowerSeries.expand 3 h3 psiSeries * qPochhammerInf 3) := by ring
    _ = (qPochhammerInf 2 ^ 8 * qPochhammerInf 3) * qPochhammerInf 6 ^ 2 := by
          rw [hstrip, hpsi3]
    _ = (psiSeries * qPochhammerInf 1) ^ 4 * qPochhammerInf 3 * qPochhammerInf 6 ^ 2 := by
          rw [psiSeries_mul_qPochhammerInf_one]; ring
    _ = psiSeries ^ 4 *
          (qPochhammerInf 1 ^ 4 * qPochhammerInf 3 * qPochhammerInf 6 ^ 2) := by ring

/-! ### 6. `eulerTheta` Logarithmic-Derivative Formulas for `ψ` and `θ_3` -/

private theorem coeff_eulerTheta {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    (eulerTheta f).coeff n = (n : R) * f.coeff n := by
  unfold eulerTheta
  cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

@[simp]
private theorem constantCoeff_eulerTheta {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    PowerSeries.constantCoeff (eulerTheta f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eulerTheta, Nat.cast_zero, zero_mul]

@[simp]
theorem unitLogDerivCoeff_zero (f : PowerSeries ℤ) : unitLogDerivCoeff f 0 = 0 := by
  unfold unitLogDerivCoeff
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_eulerTheta, zero_mul]

private theorem eulerTheta_mul {R : Type*} [CommSemiring R] (f g : PowerSeries R) :
    eulerTheta (f * g) = eulerTheta f * g + f * eulerTheta g := by
  unfold eulerTheta
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private theorem eulerTheta_expand {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0) (f : PowerSeries R) :
    eulerTheta (PowerSeries.expand m hm f) =
      PowerSeries.C (m : R) * PowerSeries.expand m hm (eulerTheta f) := by
  ext n
  rw [coeff_eulerTheta, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand m hm,
    PowerSeries.coeff_expand m hm]
  by_cases hdvd : m ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left ⟨k, rfl⟩,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm), coeff_eulerTheta]
    push_cast
    ring
  · rw [ite_eq_right hdvd, ite_eq_right hdvd, mul_zero, mul_zero]

namespace Theta3Aux

noncomputable def logDerivSeries (f : PowerSeries ℤ) : PowerSeries ℤ :=
  eulerTheta f * PowerSeries.invOfUnit f 1

theorem eulerTheta_eq_logDerivSeries_mul {f : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) :
    eulerTheta f = logDerivSeries f * f := by
  have hc : PowerSeries.constantCoeff f = ((1 : ℤˣ) : ℤ) := hf
  unfold logDerivSeries
  rw [mul_assoc, PowerSeries.invOfUnit_mul f 1 hc, mul_one]

theorem logDerivSeries_eq_of_eulerTheta_eq {f C : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) (h : eulerTheta f = C * f) :
    logDerivSeries f = C := by
  have hc : PowerSeries.constantCoeff f = ((1 : ℤˣ) : ℤ) := hf
  unfold logDerivSeries
  rw [h, mul_assoc, PowerSeries.mul_invOfUnit f 1 hc, mul_one]

theorem logDerivSeries_mul {f g : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    logDerivSeries (f * g) = logDerivSeries f + logDerivSeries g := by
  have hfg : PowerSeries.constantCoeff (f * g) = 1 := by rw [map_mul, hf, hg, mul_one]
  refine logDerivSeries_eq_of_eulerTheta_eq hfg ?_
  rw [eulerTheta_mul, eulerTheta_eq_logDerivSeries_mul hf, eulerTheta_eq_logDerivSeries_mul hg]
  ring

end Theta3Aux

theorem unitLogDerivCoeff_mul {f g : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) (n : ℕ) :
    unitLogDerivCoeff (f * g) n = unitLogDerivCoeff f n + unitLogDerivCoeff g n := by
  change (Theta3Aux.logDerivSeries (f * g)).coeff n =
    (Theta3Aux.logDerivSeries f).coeff n + (Theta3Aux.logDerivSeries g).coeff n
  rw [Theta3Aux.logDerivSeries_mul hf hg, map_add]

theorem unitLogDerivCoeff_pow {f : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) (k n : ℕ) :
    unitLogDerivCoeff (f ^ k) n = (k : ℤ) * unitLogDerivCoeff f n := by
  induction k with
  | zero =>
    simp [unitLogDerivCoeff, eulerTheta]
  | succ k ih =>
    have hfk : PowerSeries.constantCoeff (f ^ k) = 1 := by rw [map_pow, hf, one_pow]
    rw [pow_succ, unitLogDerivCoeff_mul hfk hf, ih]
    push_cast
    ring

theorem unitLogDerivCoeff_expand {f : PowerSeries ℤ} (hf : PowerSeries.constantCoeff f = 1)
    (m : ℕ) (hm : m ≠ 0) (n : ℕ) :
    unitLogDerivCoeff (PowerSeries.expand m hm f) n =
      if m ∣ n then (m : ℤ) * unitLogDerivCoeff f (n / m) else 0 := by
  have hexp_c : PowerSeries.constantCoeff (PowerSeries.expand m hm f) = 1 := by
    rw [PowerSeries.constantCoeff_expand, hf]
  have hld : Theta3Aux.logDerivSeries (PowerSeries.expand m hm f) =
      PowerSeries.C (m : ℤ) * PowerSeries.expand m hm (Theta3Aux.logDerivSeries f) := by
    refine Theta3Aux.logDerivSeries_eq_of_eulerTheta_eq hexp_c ?_
    rw [eulerTheta_expand m hm f, Theta3Aux.eulerTheta_eq_logDerivSeries_mul hf, map_mul,
      mul_assoc]
  change (Theta3Aux.logDerivSeries (PowerSeries.expand m hm f)).coeff n = _
  rw [hld, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand m hm]
  split_ifs <;> [rfl; exact mul_zero _]

namespace Theta3Aux

noncomputable def geomDivSeries (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if m ∣ n then 1 else 0

theorem dvd_iff_dvd_sub_self {m n : ℕ} (hle : m ≤ n) : m ∣ n ↔ m ∣ n - m := by
  constructor
  · rintro ⟨c, hc⟩
    cases c with
    | zero =>
      rw [Nat.mul_zero] at hc
      have hm0 : m = 0 := by omega
      simp [hm0, hc]
    | succ c =>
      refine ⟨c, ?_⟩
      rw [hc, Nat.mul_succ]; omega
  · rintro ⟨c, hc⟩
    refine ⟨c + 1, ?_⟩
    rw [Nat.mul_succ]; omega

theorem one_sub_X_pow_mul_geomDivSeries {m : ℕ} (hm : 0 < m) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) * geomDivSeries m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero =>
    have hnotle : ¬m ≤ 0 := by omega
    simp [geomDivSeries, hnotle]
  | succ k =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]
    rcases le_or_gt m (k + 1) with hle | hgt
    · rw [ite_eq_left hle, geomDivSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      by_cases hdvd : m ∣ k + 1
      · have hdvd' : m ∣ k + 1 - m := (dvd_iff_dvd_sub_self hle).mp hdvd
        simp [hdvd, hdvd']
      · have hdvd' : ¬m ∣ k + 1 - m := fun h => hdvd ((dvd_iff_dvd_sub_self hle).mpr h)
        simp [hdvd, hdvd']
    · have hnotle : ¬m ≤ k + 1 := by omega
      have hnotdvd : ¬m ∣ k + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hgt
      simp [geomDivSeries, hnotle, hnotdvd]

noncomputable def sigmaTruncSeries (N : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ Finset.range N,
    PowerSeries.C ((k + 1 : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) *
      geomDivSeries (k + 1)

theorem eulerTheta_qFact (N : ℕ) :
    eulerTheta (qFact (PowerSeries.X : PowerSeries ℤ) N) =
      -sigmaTruncSeries N * qFact (PowerSeries.X : PowerSeries ℤ) N := by
  induction N with
  | zero => simp [qFact, sigmaTruncSeries, eulerTheta]
  | succ N ih =>
    set P := qFact (PowerSeries.X : PowerSeries ℤ) N
    rw [qFact_succ, eulerTheta_mul, ih]
    have hd1 : eulerTheta (1 - (PowerSeries.X : PowerSeries ℤ) ^ (N + 1)) =
        -PowerSeries.C ((N + 1 : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (N + 1) := by
      unfold eulerTheta
      rw [map_sub, PowerSeries.derivative_one, zero_sub, PowerSeries.derivative_X_pow_succ]
      push_cast
      rw [pow_succ (PowerSeries.X : PowerSeries ℤ) N]
      ring
    have ht2 : P * eulerTheta (1 - (PowerSeries.X : PowerSeries ℤ) ^ (N + 1)) =
        -(PowerSeries.C ((N + 1 : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (N + 1) *
            geomDivSeries (N + 1)) *
          (P * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (N + 1))) := by
      have hP : P = P * ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (N + 1)) *
          geomDivSeries (N + 1)) := by
        rw [one_sub_X_pow_mul_geomDivSeries (Nat.succ_pos N), mul_one]
      rw [hd1]
      conv_lhs => rw [hP]
      ring
    have htrunc : sigmaTruncSeries (N + 1) =
        sigmaTruncSeries N +
          PowerSeries.C ((N + 1 : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (N + 1) *
            geomDivSeries (N + 1) :=
      Finset.sum_range_succ _ N
    rw [ht2, htrunc]
    ring

theorem coeff_sigmaTruncSeries_eq {N r : ℕ} (hr : r ≤ N) :
    (sigmaTruncSeries N).coeff r = ∑ d ∈ r.divisors, (d : ℤ) := by
  rw [sigmaTruncSeries, map_sum]
  cases r with
  | zero =>
    simp only [Nat.divisors_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega), mul_zero]
  | succ r' =>
    set r := r' + 1
    have hrpos : 0 < r := Nat.succ_pos r'
    have hterm : ∀ k ∈ Finset.range N,
        (PowerSeries.C ((k + 1 : ℕ) : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (k + 1) *
            geomDivSeries (k + 1)).coeff r =
          if k + 1 ∣ r then ((k + 1 : ℕ) : ℤ) else 0 := by
      intro k _
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      rcases le_or_gt (k + 1) r with hle | hgt
      · rw [ite_eq_left hle, geomDivSeries, PowerSeries.coeff_mk]
        by_cases hdvd : k + 1 ∣ r
        · have hdvd' : k + 1 ∣ r - (k + 1) := (dvd_iff_dvd_sub_self hle).mp hdvd
          simp [hdvd, hdvd']
        · have hdvd' : ¬(k + 1) ∣ r - (k + 1) :=
            fun h => hdvd ((dvd_iff_dvd_sub_self hle).mpr h)
          simp [hdvd, hdvd']
      · have hnotdvd : ¬(k + 1) ∣ r := Nat.not_dvd_of_pos_of_lt hrpos hgt
        rw [ite_eq_right (by omega), ite_eq_right hnotdvd, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => k + 1)
      (fun k hk => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hk).2, hrpos.ne'⟩)
      (fun k₁ _ k₂ _ h => by omega)
      (fun d hd => ?_)
      (fun k _ => rfl)
    have hddvd : d ∣ r := (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddvd hrpos
    have hdle : d ≤ r := Nat.le_of_dvd hrpos hddvd
    refine ⟨d - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [Nat.sub_add_cancel hdpos]

end Theta3Aux

theorem unitLogDerivCoeff_qPochhammerInf_one (n : ℕ) :
    unitLogDerivCoeff (qPochhammerInf 1) n = -∑ d ∈ n.divisors, (d : ℤ) := by
  let S1 : PowerSeries ℤ := PowerSeries.mk fun m => ∑ d ∈ m.divisors, (d : ℤ)
  have hode : eulerTheta (qPochhammerInf 1) = -S1 * qPochhammerInf 1 := by
    ext d
    set N := d + 2
    have hq := congrArg (PowerSeries.coeff d) (Theta3Aux.eulerTheta_qFact N)
    have hlhs : (eulerTheta (Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) N)).coeff d =
        (eulerTheta (qPochhammerInf 1)).coeff d := by
      rw [coeff_eulerTheta, coeff_eulerTheta]
      congr 1
      simpa using Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (step := 1) (by omega)
        (by omega : d < N)
    have hrhs : (-Theta3Aux.sigmaTruncSeries N *
          Theta3Aux.qFact (PowerSeries.X : PowerSeries ℤ) N).coeff d =
        (-S1 * qPochhammerInf 1).coeff d := by
      rw [neg_mul, neg_mul, map_neg, map_neg]
      congr 1
      refine Theta3Aux.coeff_mul_eq_of_coeff_le_eq
        (fun i hi => ?_)
        (fun i hi => by
          simpa using Theta3Aux.coeff_qFact_X_pow_eq_qPochhammerInf (step := 1) (by omega)
            (by omega : i < N))
      rw [Theta3Aux.coeff_sigmaTruncSeries_eq (by omega : i ≤ N), PowerSeries.coeff_mk]
    exact hlhs.symm.trans (hq.trans hrhs)
  have hld := Theta3Aux.logDerivSeries_eq_of_eulerTheta_eq
    (constantCoeff_qPochhammerInf (by omega)) hode
  change (Theta3Aux.logDerivSeries (qPochhammerInf 1)).coeff n = _
  rw [hld, map_neg, PowerSeries.coeff_mk]

theorem unitLogDerivCoeff_qPochhammerInf {step : ℕ} (hstep : 1 ≤ step) (n : ℕ) :
    unitLogDerivCoeff (qPochhammerInf step) n =
      if step ∣ n then -(step : ℤ) * ∑ d ∈ (n / step).divisors, (d : ℤ) else 0 := by
  have hs : step ≠ 0 := Nat.ne_of_gt hstep
  have hexp : qPochhammerInf step = PowerSeries.expand step hs (qPochhammerInf 1) := by
    rw [expand_qPochhammerInf hs (by omega), Nat.mul_one]
  rw [hexp, unitLogDerivCoeff_expand (constantCoeff_qPochhammerInf (by omega)) step hs n]
  split_ifs with hdvd
  · rw [unitLogDerivCoeff_qPochhammerInf_one]; ring
  · rfl

theorem a002129_eq_sum_divisors_sub (n : ℕ) :
    a002129 n =
      (∑ d ∈ n.divisors, (d : ℤ)) -
        if 2 ∣ n then 4 * ∑ c ∈ (n / 2).divisors, (c : ℤ) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [a002129]
  · unfold a002129
    have hterm : ∀ d ∈ n.divisors,
        (if d % 2 = 1 then (d : ℤ) else -(d : ℤ)) =
          (d : ℤ) - (if 2 ∣ d then 2 * (d : ℤ) else 0) := by
      intro d _
      by_cases h2 : 2 ∣ d
      · have hm : d % 2 ≠ 1 := by omega
        rw [ite_eq_right hm, ite_eq_left h2]; ring
      · have hm : d % 2 = 1 := by omega
        rw [ite_eq_left hm, ite_eq_right h2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    by_cases hn2 : 2 ∣ n
    · rw [ite_eq_left hn2, ← Finset.sum_filter, Finset.mul_sum]
      set m := n / 2
      have hm_eq : 2 * m = n := Nat.mul_div_cancel' hn2
      have hm0 : m ≠ 0 := by omega
      symm
      refine Finset.sum_bij (fun c _ => 2 * c)
        (fun c hc => Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hm_eq ▸ mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hc), hn0⟩,
            dvd_mul_right 2 c⟩)
        (fun c₁ _ c₂ _ h => by omega)
        (fun d hd => ?_)
        (fun c _ => by push_cast; ring)
      obtain ⟨hd_mem, c, rfl⟩ := Finset.mem_filter.mp hd
      have h2c : 2 * c ∣ 2 * m := hm_eq.symm ▸ Nat.dvd_of_mem_divisors hd_mem
      have hcm : c ∣ m := (mul_dvd_mul_iff_left (Nat.succ_ne_zero 1)).mp h2c
      exact ⟨c, Nat.mem_divisors.mpr ⟨hcm, hm0⟩, rfl⟩
    · rw [ite_eq_right hn2]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd2 : ¬(2 ∣ d) := fun h => hn2 (h.trans (Nat.dvd_of_mem_divisors hd))
      rw [ite_eq_right hd2]

theorem unitLogDerivCoeff_psiSeries_all (n : ℕ) :
    unitLogDerivCoeff psiSeries n = a002129 n := by
  have hmul := unitLogDerivCoeff_mul constantCoeff_psiSeries
    (constantCoeff_qPochhammerInf (step := 1) (by omega)) n
  rw [psiSeries_mul_qPochhammerInf_one,
    unitLogDerivCoeff_pow (constantCoeff_qPochhammerInf (step := 2) (by omega)) 2 n,
    unitLogDerivCoeff_qPochhammerInf_one,
    unitLogDerivCoeff_qPochhammerInf (step := 2) (by omega) n] at hmul
  rw [a002129_eq_sum_divisors_sub]
  push_cast at hmul
  split_ifs at hmul ⊢ <;> linarith

theorem unitLogDerivCoeff_psiSeries (n : ℕ) (_hn : 1 ≤ n) :
    unitLogDerivCoeff psiSeries n = a002129 n :=
  unitLogDerivCoeff_psiSeries_all n

theorem a002129_two_mul_of_odd {m : ℕ} (hm : m % 2 = 1) :
    a002129 (2 * m) = -a002129 m := by
  have hm0 : m ≠ 0 := by omega
  have hm_ndvd : ¬(2 ∣ m) := by omega
  have h2m_dvd : 2 ∣ 2 * m := dvd_mul_right 2 m
  have h2m_ne : 2 * m ≠ 0 := by omega
  have ham : a002129 m = ∑ c ∈ m.divisors, (c : ℤ) := by
    rw [a002129_eq_sum_divisors_sub, ite_eq_right hm_ndvd, sub_zero]
  rw [a002129_eq_sum_divisors_sub (2 * m), ite_eq_left h2m_dvd,
    Nat.mul_div_cancel_left m (Nat.succ_pos 1), ham]
  have hpart := (Finset.sum_filter_add_sum_filter_not (2 * m).divisors (2 ∣ ·)
    (fun d : ℕ => (d : ℤ))).symm
  have heven : ∑ d ∈ (2 * m).divisors.filter (2 ∣ ·), (d : ℤ) =
      2 * ∑ c ∈ m.divisors, (c : ℤ) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun c _ => 2 * c)
      (fun c hc => Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hc), h2m_ne⟩,
          dvd_mul_right 2 c⟩)
      (fun c₁ _ c₂ _ h => by omega)
      (fun d hd => ?_)
      (fun c _ => by push_cast; ring)
    obtain ⟨hd_mem, c, rfl⟩ := Finset.mem_filter.mp hd
    have hcm : c ∣ m :=
      (mul_dvd_mul_iff_left (Nat.succ_ne_zero 1)).mp (Nat.dvd_of_mem_divisors hd_mem)
    exact ⟨c, Nat.mem_divisors.mpr ⟨hcm, hm0⟩, rfl⟩
  have hodd_set : (2 * m).divisors.filter (fun d => ¬2 ∣ d) = m.divisors := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨q, hq⟩, _⟩, hd2⟩
      have hd_mod : d % 2 = 1 := by omega
      have hq_even : q % 2 = 0 := by
        have hmod := congrArg (· % 2) hq.symm
        rw [Nat.mul_mod d q 2, hd_mod, Nat.one_mul, Nat.mod_mod] at hmod
        omega
      refine ⟨⟨q / 2, ?_⟩, hm0⟩
      have hq2 : q = 2 * (q / 2) := by omega
      rw [hq2] at hq
      linarith
    · rintro ⟨hdm, _⟩
      exact ⟨⟨hdm.trans (dvd_mul_left m 2), h2m_ne⟩, fun h2 => hm_ndvd (h2.trans hdm)⟩
  rw [hpart, heven, hodd_set]
  linarith

theorem unitLogDerivCoeff_theta3Series (n : ℕ) :
    unitLogDerivCoeff theta3Series n =
      2 * a002129 n - if 2 ∣ n then 2 * a002129 (n / 2) else 0 := by
  have hmul := unitLogDerivCoeff_mul constantCoeff_theta3Series constantCoeff_psiOblSeries n
  rw [theta3Series_mul_psiOblSeries, unitLogDerivCoeff_pow constantCoeff_psiSeries 2 n,
    psiOblSeries, unitLogDerivCoeff_expand constantCoeff_psiSeries 2 (Nat.succ_ne_zero 1) n,
    unitLogDerivCoeff_psiSeries_all, unitLogDerivCoeff_psiSeries_all] at hmul
  push_cast at hmul
  linarith

theorem unitLogDerivCoeff_theta3Series_of_odd {n : ℕ} (hn : n % 2 = 1) :
    unitLogDerivCoeff theta3Series n = 2 * a002129 n := by
  have hndvd : ¬(2 ∣ n) := by omega
  rw [unitLogDerivCoeff_theta3Series, ite_eq_right hndvd, sub_zero]

theorem unitLogDerivCoeff_theta3Series_odd {n : ℕ} (hn : Odd n) :
    unitLogDerivCoeff theta3Series n = 2 * a002129 n :=
  unitLogDerivCoeff_theta3Series_of_odd (Nat.odd_iff.mp hn)

theorem unitLogDerivCoeff_theta3Series_of_mod4_eq_two {n : ℕ} (hn : n % 4 = 2) :
    unitLogDerivCoeff theta3Series n = 4 * a002129 n := by
  have hdvd : 2 ∣ n := by omega
  have hm_odd : (n / 2) % 2 = 1 := by omega
  have hn_eq : 2 * (n / 2) = n := by omega
  have ha := a002129_two_mul_of_odd hm_odd
  rw [hn_eq] at ha
  rw [unitLogDerivCoeff_theta3Series, ite_eq_left hdvd]
  linarith

end OeisA161800
