module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Conv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Polynomial.Roots
import OAI.NumberTheory.ABC.Main

@[expose] public section

/-!
Definitions and target types adapted from Formal Conjectures (Apache 2.0),
copyright 2025-2026 The Formal Conjectures Authors, pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
The merged Left to Solve arguments below are adapted for standalone use.
-/
open Filter
noncomputable def Erdos367.B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

def ConstantABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e123e2b36501ac044cc3c7a538c70b62c26bad82/reductions/Erdos935.erdos_935.parts.iii.R1.lean
section
-- Reduction Erdos935.erdos_935.parts.iii.R1 of Erdős Problem 935 (Part iii)
-- Credit: @Oceanswave

/-
# Primorial Base-Case (`ℓ = 2`) Reduction of Erdős Problem 935 (Part iii)

Reduces Erdős Problem 935(iii) (`Q_2(n(n+1)⋯(n+ℓ)) / n^(ℓ+1) → 0` for all `ℓ ≥ 2`) to the single
base case `ℓ = 2`:
1. `H1`: **Primorial Reduction from Arbitrary `ℓ ≥ 2` to `ℓ = 2`** — any prime `p` dividing both
   `A = n(n+1)(n+2)` and `B = (n+3)⋯(n+ℓ)` satisfies `p ≤ ℓ`, yielding the exact divisibility
   `Q_2(A * B) ∣ (∏_{p ≤ ℓ} p) * Q_2(A) * B` and hence `Q_2(A * B) / n^(ℓ+1) → 0` from `ℓ = 2`.
2. `H2`: **Consecutive-Triple Core (`ℓ = 2`)** — `Q_2(n(n+1)(n+2)) / n^3 → 0` as `n → ∞`.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1

open Filter
open scoped Classical

/-- Primorial reduction to `ℓ = 2`: `Q_2(n(n+1)(n+2)) / n^3 → 0` implies
`Q_2(n(n+1)⋯(n+ℓ)) / n^(ℓ+1) → 0` for every `ℓ ≥ 2`. -/
def H1 : Prop :=
  Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3)
    atTop (nhds 0) →
  ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
    atTop (nhds 0)

/-- Consecutive-triple powerful-part core (`ℓ = 2`): `Q_2(n(n+1)(n+2)) / n^3 → 0` as `n → ∞`. -/
def H2 : Prop :=
  Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3)
    atTop (nhds 0)

theorem main : H1 → H2 → (∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1)) atTop (nhds 0)) := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos935_erdos_935_parts_iii_R1
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e123e2b36501ac044cc3c7a538c70b62c26bad82/proofs/Erdos935.erdos_935.parts.iii.R1.H1.lean
section
-- Credit: @Oceanswave
/- Primorial reduction of Erdős Problem 935(iii) to `ℓ = 2` (`Erdos935.erdos_935.parts.iii.R1.H1`). -/

open Filter
open scoped Classical

private lemma B_two_ne_zero (m : ℕ) : Erdos367.B 2 m ≠ 0 := by
  unfold Erdos367.B
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp_mem : p ∈ m.factorization.support := (Finset.mem_filter.mp hp).1
  have hp_prime : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp_mem)
  exact pow_ne_zero _ hp_prime.ne_zero

private lemma B_two_factorization (m p : ℕ) :
    (Erdos367.B 2 m).factorization p =
      if 2 ≤ m.factorization p then m.factorization p else 0 := by
  unfold Erdos367.B
  rw [Nat.factorization_prod]
  · simp only [Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ m.factorization.support.filter (fun i => 2 ≤ m.factorization i),
        (q ^ m.factorization q).factorization p =
          if q = p then m.factorization p else 0 := by
      intro q hq
      have hq_supp : q ∈ m.factorization.support := (Finset.mem_filter.mp hq).1
      have hq_prime : Nat.Prime q :=
        Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_supp)
      rw [hq_prime.factorization_pow, Finsupp.single_apply]
      split_ifs with hqp
      · subst hqp; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem h2 h2
    · rfl
    · exact False.elim (h2 (Finset.mem_filter.mp hmem).2)
    · exfalso; apply hmem
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), h2⟩
    · rfl
  · intro q hq
    have hq_supp : q ∈ m.factorization.support := (Finset.mem_filter.mp hq).1
    have hq_prime : Nat.Prime q :=
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_supp)
    exact pow_ne_zero _ hq_prime.ne_zero

theorem OMA.proved_Erdos935_erdos_935_parts_iii_R1_H1 : OMA.R_Erdos935_erdos_935_parts_iii_R1.H1 := by
  intro h2 ℓ hℓ
  let P : ℕ := ∏ p ∈ (Finset.Icc 1 ℓ).filter Nat.Prime, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hP_fac : ∀ p : ℕ, Nat.Prime p → p ≤ ℓ → P.factorization p = 1 := by
    intro p hp hpℓ
    dsimp only [P]
    rw [Nat.factorization_prod]
    · simp only [Finsupp.finsetSum_apply]
      have hterm : ∀ q ∈ (Finset.Icc 1 ℓ).filter Nat.Prime,
          q.factorization p = if q = p then 1 else 0 := by
        intro q hq
        rw [(Finset.mem_filter.mp hq).2.factorization, Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpℓ⟩, hp⟩)]
    · intro q hq; exact (Finset.mem_filter.mp hq).2.ne_zero
  let C : ℝ := (P : ℝ) * (2 : ℝ) ^ (ℓ - 2)
  have hupper : Tendsto
      (fun n : ℕ => C * (((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3))
      atTop (nhds 0) := by
    simpa [mul_zero] using h2.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hupper
  filter_upwards [eventually_ge_atTop (max ℓ 1)] with n hn
  have hnℓ : ℓ ≤ n := le_trans (le_max_left ℓ 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right ℓ 1) hn
  let A : ℕ := ∏ m ∈ Finset.Icc n (n + 2), m
  let B : ℕ := ∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m
  have hA_pos : 0 < A := Finset.prod_pos fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega
  have hB_pos : 0 < B := Finset.prod_pos fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega
  have hsplit : (∏ m ∈ Finset.Icc n (n + ℓ), m) = A * B := by
    have hunion : Finset.Icc n (n + ℓ) = Finset.Icc n (n + 2) ∪ Finset.Icc (n + 3) (n + ℓ) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc n (n + 2)) (Finset.Icc (n + 3) (n + ℓ)) := by
      refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
      have := (Finset.mem_Icc.mp hm1).2
      have := (Finset.mem_Icc.mp hm2).1
      omega
    rw [hunion, Finset.prod_union hdisj]
  have hdvd : Erdos367.B 2 (A * B) ∣ P * Erdos367.B 2 A * B := by
    have hrhs_ne : P * Erdos367.B 2 A * B ≠ 0 :=
      mul_ne_zero (mul_ne_zero hP_pos.ne' (B_two_ne_zero A)) hB_pos.ne'
    rw [← Nat.factorization_le_iff_dvd (B_two_ne_zero _) hrhs_ne]
    intro p
    have hAB_fac : (A * B).factorization p = A.factorization p + B.factorization p := by
      rw [Nat.factorization_mul hA_pos.ne' hB_pos.ne', Finsupp.add_apply]
    have hRHS_fac : (P * Erdos367.B 2 A * B).factorization p =
        P.factorization p + (Erdos367.B 2 A).factorization p + B.factorization p := by
      rw [Nat.factorization_mul (mul_ne_zero hP_pos.ne' (B_two_ne_zero A)) hB_pos.ne',
        Nat.factorization_mul hP_pos.ne' (B_two_ne_zero A),
        Finsupp.add_apply, Finsupp.add_apply]
    rw [B_two_factorization, hAB_fac, hRHS_fac, B_two_factorization]
    by_cases hp : Nat.Prime p
    · split_ifs with h2ab hA2
      · omega
      · by_cases hA0 : A.factorization p = 0
        · omega
        · have hA1 : A.factorization p = 1 := by omega
          have hB1 : 1 ≤ B.factorization p := by omega
          have hpA : p ∣ A := Nat.dvd_of_factorization_pos (by omega)
          have hpB : p ∣ B := Nat.dvd_of_factorization_pos (by omega)
          obtain ⟨a, ha, hpa⟩ := hp.prime.exists_mem_finset_dvd hpA
          obtain ⟨b, hb, hpb⟩ := hp.prime.exists_mem_finset_dvd hpB
          have haI := Finset.mem_Icc.mp ha
          have hbI := Finset.mem_Icc.mp hb
          have hpℓ : p ≤ ℓ := by
            have hsub : p ∣ b - a := Nat.dvd_sub hpb hpa
            have hle := Nat.le_of_dvd (by omega) hsub
            omega
          rw [hP_fac p hp hpℓ]
          omega
      · omega
      · omega
    · rw [Nat.factorization_eq_zero_of_not_prime A hp, Nat.factorization_eq_zero_of_not_prime B hp]
      simp
  have hB_le : B ≤ (2 * n) ^ (ℓ - 2) := by
    calc B = ∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m := rfl
      _ ≤ ∏ _m ∈ Finset.Icc (n + 3) (n + ℓ), (2 * n) := by
          refine Finset.prod_le_prod fun m hm => ?_
          have := (Finset.mem_Icc.mp hm).2
          omega
      _ = (2 * n) ^ (Finset.Icc (n + 3) (n + ℓ)).card := Finset.prod_const _
      _ = (2 * n) ^ (ℓ - 2) := by
          rw [Nat.card_Icc]
          congr 1; omega
  have hnat_le : Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ≤
      P * Erdos367.B 2 A * (2 * n) ^ (ℓ - 2) := by
    rw [hsplit]
    have h1 := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hP_pos (Nat.pos_of_ne_zero (B_two_ne_zero A))) hB_pos) hdvd
    exact h1.trans (Nat.mul_le_mul_left _ hB_le)
  have hreal_le : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ≤
      C * ((Erdos367.B 2 A : ℕ) : ℝ) * (n : ℝ) ^ (ℓ - 2) := by
    have h1 : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ≤
        ((P * Erdos367.B 2 A * (2 * n) ^ (ℓ - 2) : ℕ) : ℝ) := by exact_mod_cast hnat_le
    have h2 : ((P * Erdos367.B 2 A * (2 * n) ^ (ℓ - 2) : ℕ) : ℝ) =
        C * ((Erdos367.B 2 A : ℕ) : ℝ) * (n : ℝ) ^ (ℓ - 2) := by
      dsimp only [C]
      push_cast
      rw [mul_pow]
      ring
    linarith
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow_split : (n : ℝ) ^ (ℓ + 1) = (n : ℝ) ^ 3 * (n : ℝ) ^ (ℓ - 2) := by
    rw [← pow_add]
    congr 1; omega
  rw [div_le_iff₀ (pow_pos hn_posR (ℓ + 1)), hpow_split]
  have hEq : C * (((Erdos367.B 2 A : ℕ) : ℝ) / (n : ℝ) ^ 3) * ((n : ℝ) ^ 3 * (n : ℝ) ^ (ℓ - 2)) =
      C * ((Erdos367.B 2 A : ℕ) : ℝ) * (n : ℝ) ^ (ℓ - 2) := by
    have hne : (n : ℝ) ^ 3 ≠ 0 := (pow_pos hn_posR 3).ne'
    field_simp [hne]
  linarith
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e123e2b36501ac044cc3c7a538c70b62c26bad82/reductions/Erdos935.erdos_935.parts.iii.R1.H2.R1.lean
section
-- Reduction Erdos935.erdos_935.parts.iii.R1.H2.R1 of step Erdos935.erdos_935.parts.iii.R1.H2
-- Credit: @Oceanswave

/-
# Pure-`ℕ` Cleared-Denominator & Product-Unfolded Reduction of Erdős Problem 935 part (iii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos935_erdos_935_parts_iii_R1.H2` completely out of `Tendsto`, `nhds 0`, `ℝ`,
division, and `Finset.Icc`: unfolds `∏ m ∈ Finset.Icc n (n + 2), m = n * (n + 1) * (n + 2)` and
clears denominators into the pure-`ℕ` inequality
`k * Erdos367.B 2 (n * (n + 1) * (n + 2)) ≤ n ^ 3` for every `k ≥ 1` and all sufficiently large `n`.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    k * Erdos367.B 2 (n * (n + 1) * (n + 2)) ≤ n ^ 3) →
  (
    Tendsto
      (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3)
      atTop (nhds 0)
  )

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    k * Erdos367.B 2 (n * (n + 1) * (n + 2)) ≤ n ^ 3

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e123e2b36501ac044cc3c7a538c70b62c26bad82/proofs/Erdos935.erdos_935.parts.iii.R1.H2.R1.H1.lean
section
/-
Le contrôle à toute précision entière proposé par @Oceanswave entraîne
la limite réelle de la partie (iii) d'Erdős 935.
Source : https://www.erdosproblems.com/935
-/
open Filter

theorem OMA.proved_Erdos935_erdos_935_parts_iii_R1_H2_R1_H1 : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H1 := by
  intro bounds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := (div_pos one_pos hε).trans hk
  have hprecision : 1 / (k:ℝ) < ε := by
    apply (div_lt_iff₀ hkpos).mpr
    linarith [(div_lt_iff₀ hε).mp hk]
  obtain ⟨N, hN⟩ := bounds k (by exact_mod_cast hkpos)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnpos : 0 < n := (le_max_right N 1).trans hn
  have hp : (∏ m ∈ Finset.Icc n (n+2), m) = n*(n+1)*(n+2) := by
    rw [show n+2 = (n+1)+1 by omega,
        Finset.prod_Icc_succ_top (a := n) (b := n+1) (by omega),
        Finset.prod_Icc_succ_top (a := n) (b := n) (by omega)]
    simp
  have hreal : (k : ℝ) * (Erdos367.B 2 (n*(n+1)*(n+2)) : ℝ) ≤ (n:ℝ)^3 := by
    exact_mod_cast hN n ((le_max_left N 1).trans hn)
  rw [hp, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hprecision
  exact (div_le_div_iff₀ (by positivity) hkpos).mpr (by linarith)
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e123e2b36501ac044cc3c7a538c70b62c26bad82/reductions/Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R1.lean
section
-- Reduction Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R1 of step Erdos935.erdos_935.parts.iii.R1.H2.R1.H2
-- Credit: @tox5tox5

/-
# The powerful part of `n(n+1)(n+2)` is `o(n³)`, from the abc conjecture

Write `m = n(n+1)(n+2)`, `Q = Q₂(m)` (`Erdos367.B 2 m`) and `R = rad m`. Splitting `m` into its
squarefree part `s` and `Q` gives `R = s · rad Q` and `rad Q ² ≤ Q`, so `Q · R² ≤ m²` (`H2`).

Apply abc at `ε = 1/4` to the coprime triple `1 + n(n+2) = (n+1)²`, whose radical is `R`:
`(n+1)² < K R^(5/4)`, so `(n+1)¹⁶ < K⁸ R¹⁰`. If `k Q > n³` then `n³ R² < k m²`, so
`n¹⁵ R¹⁰ < k⁵ m¹⁰ ≤ k⁵ (n+1)³⁰`. Together `n¹⁵ < K⁸ k⁵ (n+1)¹⁴ ≤ 2¹⁴ K⁸ k⁵ n¹⁴`, false once
`n > 2¹⁴ K⁸ k⁵`.

* `H1` (the hard part): the abc conjecture in its constant form. This is the statement of
  `ABC.abc.variants.lt_constant_mul`, with the radical written out as the product of the prime
  factors.
* `H2` (elementary): `Q₂(m) · rad(m)² ≤ m²`.

With `R1.H1` of `Erdos935.erdos_935.parts.iii.R1` and `R1.H1` of its `H2.R1`, this makes all of
Erdős 935 (iii) follow from abc.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1

/-- The abc conjecture, constant form (the statement of `ABC.abc.variants.lt_constant_mul`, with
the radical written out). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

/-- The powerful part times the square of the radical is at most the square. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Erdos367.B 2 m * (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m ^ 2

lemma pairwise_of_sum (A B : ℕ) (hAB : A.Coprime B) :
    ({A, B, A + B} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : A.Coprime (A + B) := Nat.coprime_self_add_right.mpr hAB
  have h2 : B.Coprime (A + B) := Nat.coprime_add_self_right.mpr hAB.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

lemma primeFactors_triple (n : ℕ) (hn : 1 ≤ n) :
    (1 * (n * (n + 2)) * (n + 1) ^ 2).primeFactors = (n * (n + 1) * (n + 2)).primeFactors := by
  have h0 : n ≠ 0 := by omega
  have h1 : n + 1 ≠ 0 := by omega
  have h2 : n + 2 ≠ 0 := by omega
  rw [one_mul, Nat.primeFactors_mul (mul_ne_zero h0 h2) (pow_ne_zero 2 h1),
    Nat.primeFactors_pow _ two_ne_zero, Nat.primeFactors_mul h0 h2,
    Nat.primeFactors_mul (mul_ne_zero h0 h1) h2, Nat.primeFactors_mul h0 h1,
    Finset.union_right_comm]

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H2 := by
  intro habc hB k hk
  obtain ⟨K, hK⟩ := habc (1 / 4) (by norm_num)
  refine ⟨⌈2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5⌉₊ + 1, fun n hn => ?_⟩
  by_contra hcon
  push Not at hcon
  have hn1 : 1 ≤ n := by omega
  have hcop : ({1, n * (n + 2), (n + 1) ^ 2} : Set ℕ).Pairwise Nat.Coprime := by
    have h := pairwise_of_sum 1 (n * (n + 2)) (Nat.coprime_one_left _)
    have e : 1 + n * (n + 2) = (n + 1) ^ 2 := by ring
    rwa [e] at h
  have habc' := hK 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (by positivity) (by positivity) hcop
    (by ring)
  rw [primeFactors_triple n hn1] at habc'
  set m := n * (n + 1) * (n + 2) with hm
  set R := ∏ p ∈ m.primeFactors, p with hR
  have hm0 : 0 < m := by positivity
  have hQR : Erdos367.B 2 m * R ^ 2 ≤ m ^ 2 := hB m hm0
  have hR0 : 0 < R := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have h1 : n ^ 3 * R ^ 2 < k * m ^ 2 := by
    calc n ^ 3 * R ^ 2 < k * Erdos367.B 2 m * R ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hcon (by positivity)
      _ = k * (Erdos367.B 2 m * R ^ 2) := by ring
      _ ≤ k * m ^ 2 := Nat.mul_le_mul_left k hQR
  have h2 : n ^ 15 * R ^ 10 < k ^ 5 * m ^ 10 := by
    have := Nat.pow_lt_pow_left h1 (by norm_num : (5 : ℕ) ≠ 0)
    calc n ^ 15 * R ^ 10 = (n ^ 3 * R ^ 2) ^ 5 := by ring
      _ < (k * m ^ 2) ^ 5 := this
      _ = k ^ 5 * m ^ 10 := by ring
  set r : ℝ := (R : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) < (((n + 1) ^ 2 : ℕ) : ℝ) := by positivity
  have e8 : (r ^ (1 + 1 / 4 : ℝ)) ^ 8 = r ^ 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    norm_num
  have h3 : (((n + 1) ^ 2 : ℕ) : ℝ) ^ 8 < K ^ 8 * r ^ 10 := by
    have := pow_lt_pow_left₀ habc' hc0.le (by norm_num : (8 : ℕ) ≠ 0)
    rwa [mul_pow, e8] at this
  have hK8 : 0 ≤ K ^ 8 := by positivity
  have h2r : (n : ℝ) ^ 15 * r ^ 10 < (k : ℝ) ^ 5 * (m : ℝ) ^ 10 := by
    rw [hr]
    exact_mod_cast h2
  have hmle : (m : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
    have : m ≤ (n + 1) ^ 3 := by rw [hm]; nlinarith
    exact_mod_cast this
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn15 : (0 : ℝ) < (n : ℝ) ^ 15 := pow_pos (by linarith) 15
  have hn14 : (0 : ℝ) < (n : ℝ) ^ 14 := pow_pos (by linarith) 14
  have hk5 : (0 : ℝ) ≤ (k : ℝ) ^ 5 := by positivity
  have key : (n : ℝ) ^ 15 * ((n : ℝ) + 1) ^ 16 < K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 30 := by
    have hc8 : (((n + 1) ^ 2 : ℕ) : ℝ) ^ 8 = ((n : ℝ) + 1) ^ 16 := by push_cast; ring
    calc (n : ℝ) ^ 15 * ((n : ℝ) + 1) ^ 16 = (n : ℝ) ^ 15 * (((n + 1) ^ 2 : ℕ) : ℝ) ^ 8 := by
          rw [hc8]
      _ < (n : ℝ) ^ 15 * (K ^ 8 * r ^ 10) := mul_lt_mul_of_pos_left h3 hn15
      _ = K ^ 8 * ((n : ℝ) ^ 15 * r ^ 10) := by ring
      _ ≤ K ^ 8 * ((k : ℝ) ^ 5 * (m : ℝ) ^ 10) := mul_le_mul_of_nonneg_left h2r.le hK8
      _ ≤ K ^ 8 * ((k : ℝ) ^ 5 * (((n : ℝ) + 1) ^ 3) ^ 10) := by gcongr
      _ = K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 30 := by ring
  have key2 : (n : ℝ) ^ 15 < K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 14 := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 16 := by positivity
    have : (n : ℝ) ^ 15 * ((n : ℝ) + 1) ^ 16 <
        (K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 14) * ((n : ℝ) + 1) ^ 16 := by
      calc (n : ℝ) ^ 15 * ((n : ℝ) + 1) ^ 16 < K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 30 := key
        _ = (K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 14) * ((n : ℝ) + 1) ^ 16 := by ring
    exact lt_of_mul_lt_mul_right this hpos.le
  have hle2 : ((n : ℝ) + 1) ^ 14 ≤ 2 ^ 14 * (n : ℝ) ^ 14 := by
    calc ((n : ℝ) + 1) ^ 14 ≤ (2 * (n : ℝ)) ^ 14 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 14
      _ = 2 ^ 14 * (n : ℝ) ^ 14 := by ring
  have key3 : (n : ℝ) < 2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5 := by
    have : (n : ℝ) * (n : ℝ) ^ 14 < (2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5) * (n : ℝ) ^ 14 := by
      calc (n : ℝ) * (n : ℝ) ^ 14 = (n : ℝ) ^ 15 := by ring
        _ < K ^ 8 * (k : ℝ) ^ 5 * ((n : ℝ) + 1) ^ 14 := key2
        _ ≤ K ^ 8 * (k : ℝ) ^ 5 * (2 ^ 14 * (n : ℝ) ^ 14) :=
            mul_le_mul_of_nonneg_left hle2 (mul_nonneg hK8 hk5)
        _ = (2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5) * (n : ℝ) ^ 14 := by ring
    exact lt_of_mul_lt_mul_right this hn14.le
  have hceil : 2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5 ≤ (⌈2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hn' : ((⌈2 ^ 14 * K ^ 8 * (k : ℝ) ^ 5⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
  linarith

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e123e2b36501ac044cc3c7a538c70b62c26bad82/proofs/Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R1.H2.lean
section
-- P. Erdős (1976), Problems and results on number theoretic properties of consecutive integers
-- and related questions, pp. 25–44. https://www.erdosproblems.com/935
-- Erdős 935(iii), reduction by tox5tox5. Mathlib's Nat factorization API
-- (Stuart Presnell and contributors) lets us compare the exponents prime by prime.
theorem OMA.proved_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1_H2 : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  unfold Erdos367.B
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [Nat.support_factorization, Finset.prod_filter, ← Finset.prod_pow,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp => ?_
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [← pow_mul]
  split_ifs
  · rw [← pow_add]
    exact Nat.pow_le_pow_right h (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right h (by omega)
end

namespace ABCConsequences

theorem consecutivePowerfulPart (abcBound : ConstantABC) :
    (∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1)) atTop (nhds 0)) :=
  OMA.R_Erdos935_erdos_935_parts_iii_R1.main
    OMA.proved_Erdos935_erdos_935_parts_iii_R1_H1
    (OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.main
    OMA.proved_Erdos935_erdos_935_parts_iii_R1_H2_R1_H1
    (OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1.main
    abcBound
    OMA.proved_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1_H2))


end ABCConsequences

section

/-!
An elementary polynomial folding lemma for the Erdős 935 certificate.
-/

namespace E935

open Polynomial

private theorem ordered_fold (a : ℤ) (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ∃ (g R : ℤ[X]) (v : ℤ) (m : ℕ),
      v ≠ 0 ∧ g.leadingCoeff > 0 ∧ 2 ≤ g.natDegree ∧ R ≠ 0 ∧
      R.natDegree + 2 ≤ g.natDegree ∧
      g * (g - C v) ∣
        ((X - C a) * (X - C (a + A)) * (X - C (a + A + B)) * R) ^ m := by
  let b : ℤ := a + A
  let c : ℤ := b + B
  let g : ℤ[X] := (X - C a) ^ A * (X - C c) ^ B
  let v : ℤ := (A : ℤ) ^ A * (-(B : ℤ)) ^ B
  have hg0 : g ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a))
      (pow_ne_zero _ (X_sub_C_ne_zero c))
  have hv0 : v ≠ 0 := by
    dsimp [v]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hA.ne'))
      (pow_ne_zero _ (neg_ne_zero.mpr (by exact_mod_cast hB.ne')))
  have hgb : eval b g = v := by
    simp only [g, eval_mul, eval_pow, eval_sub, eval_X, eval_C, b, c, v]
    congr 2 <;> ring
  have hdgb : eval b (derivative g) = 0 := by
    simp only [g, derivative_mul, derivative_pow, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one, eval_add, eval_mul, eval_C, eval_pow,
      eval_sub, eval_X, b, c]
    have hAp : A - 1 + 1 = A := Nat.sub_add_cancel hA
    have hBp : B - 1 + 1 = B := Nat.sub_add_cancel hB
    rw [show (a + (A : ℤ) - a) = (A : ℤ) by ring,
      show (a + (A : ℤ) - (a + (A : ℤ) + (B : ℤ))) = -(B : ℤ) by ring]
    calc
      (A : ℤ) * (A : ℤ) ^ (A - 1) * (-(B : ℤ)) ^ B +
          (A : ℤ) ^ A * ((B : ℤ) * (-(B : ℤ)) ^ (B - 1)) =
        (A : ℤ) ^ A * (-(B : ℤ)) ^ B -
          (A : ℤ) ^ A * (-(B : ℤ)) ^ B := by
            have hleft : (A : ℤ) * (A : ℤ) ^ (A - 1) = (A : ℤ) ^ A := by
              rw [mul_comm, ← pow_succ, hAp]
            have hright : (B : ℤ) * (-(B : ℤ)) ^ (B - 1) =
                - (-(B : ℤ)) ^ B := by
              calc
                _ = - (-(B : ℤ) * (-(B : ℤ)) ^ (B - 1)) := by ring
                _ = _ := by
                  congr 1
                  rw [← pow_succ', hBp]
            rw [hleft, hright]
            ring
      _ = 0 := by ring
  have hsub0 : g - C v ≠ 0 := by
    intro h
    have heq : g = C v := sub_eq_zero.mp h
    have := congrArg natDegree heq
    have hgdeg : 0 < g.natDegree := by
      simp only [g, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a))
        (pow_ne_zero _ (X_sub_C_ne_zero c)), natDegree_pow,
        natDegree_X_sub_C]
      omega
    simpa [hgdeg.ne'] using this
  have hroot : (g - C v).IsRoot b := by
    rw [IsRoot, eval_sub, eval_C, hgb, sub_self]
  have hdroot : (derivative (g - C v)).IsRoot b := by
    rw [IsRoot, derivative_sub, derivative_C, sub_zero, hdgb]
  have hsq : (X - C b) ^ 2 ∣ g - C v := by
    rw [← le_rootMultiplicity_iff hsub0]
    exact (one_lt_rootMultiplicity_iff_isRoot hsub0).2 ⟨hroot, hdroot⟩
  obtain ⟨R, hR⟩ := hsq
  have hlin0 : (X - C b : ℤ[X]) ^ 2 ≠ 0 :=
    pow_ne_zero _ (X_sub_C_ne_zero b)
  have hR0 : R ≠ 0 := by
    intro h
    apply hsub0
    rw [hR, h]
    simp
  have hdeg_g : g.natDegree = A + B := by
    simp only [g, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a))
      (pow_ne_zero _ (X_sub_C_ne_zero c)), natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hdeg_R : R.natDegree + 2 = g.natDegree := by
    have hdeg_sub : (g - C v).natDegree = g.natDegree := by
      exact natDegree_sub_C
    rw [← hdeg_sub, hR, natDegree_mul hlin0 hR0, natDegree_pow,
      natDegree_X_sub_C]
    omega
  have hlc : 0 < g.leadingCoeff := by
    have hm : g.Monic := ((monic_X_sub_C a).pow A).mul ((monic_X_sub_C c).pow B)
    rw [hm.leadingCoeff]
    norm_num
  let F : ℤ[X] := (X - C a) * (X - C b) * (X - C c)
  let base : ℤ[X] := F * R
  have hLa : (X - C a : ℤ[X]) ∣ F := ⟨(X - C b) * (X - C c), by
    dsimp [F]; ring⟩
  have hLb : (X - C b : ℤ[X]) ∣ F := ⟨(X - C a) * (X - C c), by
    dsimp [F]; ring⟩
  have hLc : (X - C c : ℤ[X]) ∣ F := ⟨(X - C a) * (X - C b), by
    dsimp [F]; ring⟩
  have hgF : g ∣ F ^ (A + B) := by
    have hh := mul_dvd_mul (pow_dvd_pow_of_dvd hLa A) (pow_dvd_pow_of_dvd hLc B)
    rw [← pow_add] at hh
    exact hh
  have hgb : g ∣ base ^ (A + B) :=
    hgF.trans (pow_dvd_pow_of_dvd (dvd_mul_right F R) (A + B))
  have hsubb : g - C v ∣ base ^ 2 := by
    rw [hR]
    have hh := mul_dvd_mul (pow_dvd_pow_of_dvd hLb 2)
      (dvd_pow_self R (show (2 : ℕ) ≠ 0 by norm_num))
    rw [mul_pow]
    exact hh
  refine ⟨g, R, v, A + B + 2, hv0, hlc, ?_, hR0, hdeg_R.le, ?_⟩
  · rw [hdeg_g]
    omega
  · have hh := mul_dvd_mul hgb hsubb
    rw [← pow_add] at hh
    simpa [base, F, b, c, add_assoc] using hh

private theorem ordered_int_fold (a b c : ℤ) (hab : a < b) (hbc : b < c) :
    ∃ (g R : ℤ[X]) (v : ℤ) (m : ℕ),
      v ≠ 0 ∧ g.leadingCoeff > 0 ∧ 2 ≤ g.natDegree ∧ R ≠ 0 ∧
      R.natDegree + 2 ≤ g.natDegree ∧
      g * (g - C v) ∣
        ((X - C a) * (X - C b) * (X - C c) * R) ^ m := by
  let A := (b - a).natAbs
  let B := (c - b).natAbs
  have hA : 0 < A := Int.natAbs_pos.mpr (sub_ne_zero.mpr hab.ne')
  have hB : 0 < B := Int.natAbs_pos.mpr (sub_ne_zero.mpr hbc.ne')
  have hAc : (A : ℤ) = b - a := Int.natAbs_of_nonneg (sub_nonneg.mpr hab.le)
  have hBc : (B : ℤ) = c - b := Int.natAbs_of_nonneg (sub_nonneg.mpr hbc.le)
  have hab' : a + (A : ℤ) = b := by rw [hAc]; ring
  have hbc' : b + (B : ℤ) = c := by rw [hBc]; ring
  obtain ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv⟩ := ordered_fold a A B hA hB
  exact ⟨g,R,v,m,hv,hg,hd,hR,hRd,by simpa only [hab', hbc'] using hdiv⟩

theorem fold_three (k u : ℤ) (hk : k ≠ 0) (hu : u ≠ 0) (huk : u ≠ k) :
    ∃ (g R : ℤ[X]) (v : ℤ) (m : ℕ),
      v ≠ 0 ∧ g.leadingCoeff > 0 ∧ 2 ≤ g.natDegree ∧ R ≠ 0 ∧
      R.natDegree + 2 ≤ g.natDegree ∧
      g * (g - C v) ∣ (X * (X - C k) * (X - C u) * R) ^ m := by
  rcases lt_or_gt_of_ne hk with hkneg | hkpos
  · rcases lt_or_gt_of_ne hu with huneg | hupos
    · rcases lt_or_gt_of_ne huk.symm with hku | huk'
      · obtain ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv⟩ := ordered_int_fold k u 0 hku huneg
        refine ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv.trans (dvd_of_eq ?_)⟩
        congr 1
        simp only [map_zero, sub_zero]
        ring
      · obtain ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv⟩ := ordered_int_fold u k 0 huk' hkneg
        refine ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv.trans (dvd_of_eq ?_)⟩
        congr 1
        simp only [map_zero, sub_zero]
        ring
    · obtain ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv⟩ := ordered_int_fold k 0 u hkneg hupos
      refine ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv.trans (dvd_of_eq ?_)⟩
      congr 1
      simp only [map_zero, sub_zero]
      ring
  · rcases lt_or_gt_of_ne hu with huneg | hupos
    · obtain ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv⟩ := ordered_int_fold u 0 k huneg hkpos
      refine ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv.trans (dvd_of_eq ?_)⟩
      congr 1
      simp only [map_zero, sub_zero]
      ring
    · rcases lt_or_gt_of_ne huk.symm with hku | huk'
      · obtain ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv⟩ := ordered_int_fold 0 k u hkpos hku
        refine ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv.trans (dvd_of_eq ?_)⟩
        congr 1
        simp only [map_zero, sub_zero]
      · obtain ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv⟩ := ordered_int_fold 0 u k hupos huk'
        refine ⟨g,R,v,m,hv,hg,hd,hR,hRd,hdiv.trans (dvd_of_eq ?_)⟩
        congr 1
        simp only [map_zero, sub_zero]
        ring

end E935

end

section

/-! Finite-set induction for the polynomial certificate used in the Erdős 935 argument. -/

namespace E935

open Polynomial

theorem finite_certificate (A : Finset ℤ) :
    ∃ (P U : ℤ[X]) (k : ℤ) (m : ℕ),
      k ≠ 0 ∧
      P.leadingCoeff > 0 ∧
      0 < P.natDegree ∧
      U ≠ 0 ∧
      U.natDegree ≤ P.natDegree + 1 ∧
      0 < m ∧
      P * (P - C k) ∣ U ^ m ∧
      ∀ a ∈ A, (X - C a) ∣ U := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      have hsub : (X : ℤ[X]) - 1 ≠ 0 := by
        simpa using X_sub_C_ne_zero (1 : ℤ)
      have hmul : (X : ℤ[X]) * (X - 1) ≠ 0 := mul_ne_zero X_ne_zero hsub
      refine ⟨X, X * (X - 1), 1, 1, by norm_num, ?_, ?_, hmul, ?_, by norm_num, ?_, ?_⟩
      · simp
      · simp
      · rw [natDegree_mul X_ne_zero hsub]
        rw [show (1 : ℤ[X]) = C 1 by simp, natDegree_sub_C, natDegree_X]
      · simp
      · simp
  | @insert a A ha ih =>
      obtain ⟨P, U, k, m, hk, hlcP, hdegP, hU, hdegU, hm, hPU, hA⟩ := ih
      by_cases hXa : X - C a ∣ U
      · exact ⟨P, U, k, m, hk, hlcP, hdegP, hU, hdegU, hm, hPU,
          fun b hb => (Finset.mem_insert.mp hb).elim (fun h => h ▸ hXa) (hA b)⟩
      · let u : ℤ := eval a P
        have hu : u ≠ 0 := by
          intro hu0
          have hroot : IsRoot P a := by simpa [IsRoot, u] using hu0
          have hxP : X - C a ∣ P := dvd_iff_isRoot.mpr hroot
          have hxD : X - C a ∣ P * (P - C k) := dvd_mul_of_dvd_left hxP _
          have hxpow : X - C a ∣ U ^ m := hxD.trans hPU
          exact hXa ((prime_X_sub_C a).dvd_of_dvd_pow hxpow)
        have huk : u ≠ k := by
          intro huk0
          have hroot : IsRoot (P - C k) a := by
            simp [IsRoot, u, huk0]
          have hxQ : X - C a ∣ P - C k := dvd_iff_isRoot.mpr hroot
          have hxD : X - C a ∣ P * (P - C k) := dvd_mul_of_dvd_right hxQ _
          have hxpow : X - C a ∣ U ^ m := hxD.trans hPU
          exact hXa ((prime_X_sub_C a).dvd_of_dvd_pow hxpow)
        obtain ⟨g, R, v, r, hv, hlcg, hdegg, hR, hdegR, hg⟩ :=
          fold_three k u hk hu huk
        have hrootu : IsRoot (P - C u) a := by
          simp [IsRoot, u]
        have hXu : X - C a ∣ P - C u := dvd_iff_isRoot.mpr hrootu
        have hPCu : P - C u ≠ 0 := by
          intro h
          have hd := congrArg natDegree h
          rw [natDegree_sub_C, natDegree_zero] at hd
          omega
        have hRP : R.comp P ≠ 0 := by
          intro h
          rw [comp_eq_zero_iff] at h
          rcases h with hR0 | ⟨_, hconst⟩
          · exact hR hR0
          · have hd := congrArg natDegree hconst
            rw [natDegree_C] at hd
            omega
        let P' : ℤ[X] := g.comp P
        let Q : ℤ[X] := (P - C u) * (R.comp P)
        let U' : ℤ[X] := U * Q
        have hQ : Q ≠ 0 := by
          exact mul_ne_zero hPCu hRP
        have hU' : U' ≠ 0 := mul_ne_zero hU hQ
        have hcomp :
            P' * (P' - C v) ∣
              (P * (P - C k) * (P - C u) * (R.comp P)) ^ r := by
          obtain ⟨w, hw⟩ := hg
          refine ⟨w.comp P, ?_⟩
          have hc := congrArg (fun z : ℤ[X] => z.comp P) hw
          simpa [P', mul_comp, sub_comp, pow_comp] using hc
        have hV :
            P * (P - C k) * (P - C u) * (R.comp P) ∣ U ^ m * Q := by
          obtain ⟨w, hw⟩ := hPU
          refine ⟨w, ?_⟩
          dsimp [Q]
          rw [hw]
          ring
        have hW : U ^ m * Q ∣ U' ^ m := by
          have hQpow : Q ∣ Q ^ m := dvd_pow_self Q (Nat.ne_of_gt hm)
          have := mul_dvd_mul_left (U ^ m) hQpow
          simpa [U', mul_pow] using this
        have hfinal : P' * (P' - C v) ∣ U' ^ (m * r) := by
          refine hcomp.trans ?_
          have hpow := pow_dvd_pow_of_dvd (hV.trans hW) r
          simpa [pow_mul] using hpow
        have hlcP' : P'.leadingCoeff > 0 := by
          dsimp [P']
          rw [leadingCoeff_comp (Nat.ne_of_gt hdegP)]
          exact mul_pos hlcg (pow_pos hlcP _)
        have hdegP' : 0 < P'.natDegree := by
          dsimp [P']
          rw [natDegree_comp]
          exact Nat.mul_pos (by omega) hdegP
        have hdegRP : (R.comp P).natDegree = R.natDegree * P.natDegree :=
          natDegree_comp
        have hdegQ :
            Q.natDegree =
              P.natDegree + R.natDegree * P.natDegree := by
          dsimp [Q]
          rw [natDegree_mul hPCu hRP, natDegree_sub_C, hdegRP]
        have hdegP'eq : P'.natDegree = g.natDegree * P.natDegree := by
          dsimp [P']
          rw [natDegree_comp]
        have hdegU' : U'.natDegree ≤ P'.natDegree + 1 := by
          rw [show U'.natDegree = U.natDegree + Q.natDegree by
            exact natDegree_mul hU hQ]
          rw [hdegQ, hdegP'eq]
          have hmul := Nat.mul_le_mul_right P.natDegree hdegR
          calc
            U.natDegree + (P.natDegree + R.natDegree * P.natDegree)
                ≤ (P.natDegree + 1) +
                    (P.natDegree + R.natDegree * P.natDegree) :=
              Nat.add_le_add_right hdegU _
            _ = (R.natDegree + 2) * P.natDegree + 1 := by ring
            _ ≤ g.natDegree * P.natDegree + 1 := Nat.add_le_add_right hmul 1
        refine ⟨P', U', v, m * r, hv, hlcP', hdegP', hU', hdegU', ?_, hfinal, ?_⟩
        · exact Nat.mul_pos hm (by
            by_contra hr
            have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
            have hone : g * (g - C v) ∣ 1 := by simpa [hr0] using hg
            have hgu : IsUnit g :=
              isUnit_iff_dvd_one.mpr ((dvd_mul_right g (g - C v)).trans hone)
            have hd0 := natDegree_eq_zero_of_isUnit hgu
            omega)
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hXu.trans (dvd_mul_right (P - C u) (R.comp P))
              |>.trans (dvd_mul_of_dvd_right (by rfl) U)
          · exact (hA b hb).trans (dvd_mul_right U Q)

theorem covering (A : Finset ℤ) :
    ∃ (P U : ℤ[X]) (k : ℤ) (m : ℕ),
      k ≠ 0 ∧
      P.leadingCoeff > 0 ∧
      0 < P.natDegree ∧
      U ≠ 0 ∧
      U.natDegree ≤ P.natDegree + 1 ∧
      P * (P - C k) ∣ U ^ m ∧
      ∀ a ∈ A, (X - C a) ∣ U := by
  obtain ⟨P, U, k, m, hk, hlc, hdeg, hU, hUdeg, _, hdiv, hA⟩ :=
    finite_certificate A
  exact ⟨P, U, k, m, hk, hlc, hdeg, hU, hUdeg, hdiv, hA⟩

end E935

end

section

/-! Extract the marked linear factors, each once, from the covering polynomial. -/
namespace E935
open Polynomial Finset

private theorem remove_linear (l : ℕ) (U : ℤ[X]) (hu : U ≠ 0)
    (h : ∀ i : ℕ, i < l → eval (-(i : ℤ)) U = 0) :
    ∃ T : ℤ[X], T ≠ 0 ∧ U = (∏ i ∈ range l, (X + C (i : ℤ))) * T ∧
      U.natDegree = l + T.natDegree := by
  induction l generalizing U with
  | zero => exact ⟨U,hu,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr (show IsRoot U (-(l : ℤ)) from h l (by omega))
    rw [map_neg, sub_neg_eq_add] at hV
    have hv : V ≠ 0 := by intro e; simp [e] at hV; exact hu hV
    have hl : ∀ i : ℕ, i < l → eval (-(i : ℤ)) V = 0 := by
      intro i hi
      have hh := h i (by omega)
      rw [hV,eval_mul,eval_add,eval_X,eval_C] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by omega)
    obtain ⟨T,ht,he,hd⟩ := ih V hv hl
    have hx : (X + C (l : ℤ)) ≠ 0 := by
      intro e; rw [e, zero_mul] at hV; exact hu hV
    refine ⟨T,ht,?_,?_⟩
    · rw [hV,he,prod_range_succ]; ring
    · rw [hV, natDegree_mul hx hv, natDegree_X_add_C, hd]; omega

theorem extract_certificate
    (cover : ∀ A : Finset ℤ, ∃ (P U : ℤ[X]) (k : ℤ) (m : ℕ),
      k ≠ 0 ∧ P.leadingCoeff > 0 ∧ 0 < P.natDegree ∧ U ≠ 0 ∧
      U.natDegree ≤ P.natDegree + 1 ∧ P * (P - C k) ∣ U^m ∧
      ∀ a ∈ A, (X - C a) ∣ U)
    (l : ℕ) : ∃ (P T : ℤ[X]) (k : ℤ) (m : ℕ), T ≠ 0 ∧ k ≠ 0 ∧
      P.leadingCoeff > 0 ∧ 0 < P.natDegree ∧ T.natDegree + l ≤ P.natDegree ∧
      P * (P - C k) ∣ ((∏ i ∈ range (l+1), (X + C (i : ℤ))) * T)^m := by
  obtain ⟨P,U,k,m,hk,hp,hd,hu,hdg,hdiv,hr⟩ := cover ((range (l+1)).image (fun i : ℕ => -(i : ℤ)))
  have he : ∀ i : ℕ, i < l+1 → eval (-(i : ℤ)) U = 0 := fun i hi =>
    dvd_iff_isRoot.mp (hr _ (mem_image_of_mem _ (mem_range.mpr hi)))
  obtain ⟨T,ht,heq,hdeg⟩ := remove_linear (l+1) U hu he
  exact ⟨P,T,k,m,ht,hk,hp,hd,by omega,by rw [← heq]; exact hdiv⟩
end E935

end

section
/-! Evaluating a polynomial certificate for a consecutive interval. -/
open Polynomial Filter Finset

namespace E935

private theorem partial_bound (P : ℤ[X]) (d n : ℕ) (hn : 1 ≤ n) :
    |∑ i ∈ range (d+1), P.coeff i * (n : ℤ)^i| ≤
      (∑ i ∈ range (d+1), |P.coeff i|) * (n : ℤ)^d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn)
    (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)

private theorem lower_bound (P : ℤ[X]) (hp : 0 < P.leadingCoeff)
    (hd : 0 < P.natDegree) (k : ℤ) :
    ∀ᶠ n : ℕ in atTop, (k.natAbs : ℤ) < P.eval (n : ℤ) ∧
      (n : ℝ)^P.natDegree ≤ 2 * ((P.eval (n : ℤ) : ℤ) : ℝ) := by
  let d := P.natDegree - 1
  have he : P.natDegree = d + 1 := by omega
  let S := ∑ i ∈ range (d+1), |P.coeff i|
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually (eventually_ge_atTop (2*S)),
    eventually_gt_atTop (2*k.natAbs)] with n hn hS hk
  have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have lead : 1 ≤ P.coeff (d+1) := by
    rw [← he]; exact hp
  have hle : (n : ℤ)^P.natDegree ≤ 2 * P.eval (n : ℤ) := by
    rw [eval_eq_sum_range, he, sum_range_succ]
    have h := (abs_le.mp (partial_bound P d n hn)).1
    change -(S * (n : ℤ)^d) ≤ _ at h
    have hu := mul_le_mul_of_nonneg_right hS (show 0 ≤ (n : ℤ)^d by positivity)
    have hv := mul_le_mul_of_nonneg_right lead (show 0 ≤ (n : ℤ)^(d+1) by positivity)
    rw [pow_succ] at hv ⊢
    linarith
  constructor
  · have hh := pow_le_pow_right₀ h1 hd
    rw [pow_one] at hh
    omega
  · exact_mod_cast hle

private theorem upper_bound (T : ℤ[X]) (ht : T ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      T.eval (n : ℤ) ≠ 0 ∧ ((T.eval (n : ℤ)).natAbs : ℝ) ≤ B * (n : ℝ)^T.natDegree := by
  let S := ∑ i ∈ range (T.natDegree+1), |T.coeff i|
  have hs : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg _
  refine ⟨((S+1 : ℤ) : ℝ), by exact_mod_cast (show 0 < S+1 by omega), ?_⟩
  have hf := (finite_setOfPred_isRoot ht).eventually_cofinite_notMem
  have hh : ∀ᶠ z : ℤ in atTop, T.eval z ≠ 0 := hf.filter_mono atTop_le_cofinite
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hh] with n hn h
  refine ⟨h, ?_⟩
  have hv : ((T.eval (n : ℤ)).natAbs : ℤ) ≤ (S+1) * (n : ℤ)^T.natDegree := by
    rw [Int.natCast_natAbs, eval_eq_sum_range]
    exact (partial_bound _ _ _ hn).trans
      (mul_le_mul_of_nonneg_right (show S ≤ S + 1 by omega) (by positivity))
  have hv' := (Int.cast_le (R := ℝ)).mpr hv
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_pow] at hv'
  exact hv'

private theorem rad_transfer {x a b m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : x ∣ (a*b)^m) :
    (∏ p ∈ x.primeFactors, p) ≤ (∏ p ∈ a.primeFactors, p) * b := by
  have hab := mul_ne_zero ha hb
  have hsub : x.primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    have hm := Nat.primeFactors_mono hd (pow_ne_zero m hab)
    by_cases h : m = 0
    · simp [h] at hm
      rcases hm with rfl | rfl <;> simp
    rw [Nat.primeFactors_pow _ h, Nat.primeFactors_mul ha hb] at hm
    exact hm
  have hpos : 0 < (∏ p ∈ a.primeFactors, p) * b :=
    mul_pos (prod_pos fun _ h => Nat.pos_of_mem_primeFactors h) (Nat.pos_of_ne_zero hb)
  refine Nat.le_of_dvd hpos ((prod_dvd_prod_of_subset _ _ id hsub).trans ?_)
  refine dvd_trans ?_ (mul_dvd_mul_left _ (Nat.prod_primeFactors_dvd b))
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem eval_interval (n l : ℕ) :
    eval (n : ℤ) (∏ i ∈ range (l+1), (X + C (i : ℤ))) =
      ((∏ m ∈ Icc n (n+l), m : ℕ) : ℤ) := by
  rw [eval_prod, Nat.cast_prod]
  refine prod_bij (fun i _ => n+i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi; rw [mem_Icc]; omega
  · intros; omega
  · intro b hb; rw [mem_Icc] at hb; exact ⟨b-n, mem_range.mpr (by omega), by omega⟩
  · intros; simp

end E935

namespace E935

theorem transfer (l : ℕ) (P T : ℤ[X]) (k : ℤ) (m : ℕ) (ht : T ≠ 0)
    (hp : P.leadingCoeff > 0) (hd : 0 < P.natDegree)
    (hdiv : P * (P - C k) ∣ ((∏ i ∈ range (l+1), (X + C (i : ℤ))) * T)^m)
    (δ : ℝ) (hdlt : 0 < δ)
    (hshift : ∃ K : ℝ, 0 < K ∧ ∀ z : ℤ, k.natAbs < z → (z : ℝ) ≤
      K * ((∏ p ∈ (z * (z-k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1+δ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ)^P.natDegree ≤ K *
      (((∏ p ∈ (∏ j ∈ Icc n (n+l), j).primeFactors, p : ℕ) : ℝ) *
      (n : ℝ)^T.natDegree) ^ (1+δ) := by
  obtain ⟨B,hB,hT⟩ := upper_bound T ht
  obtain ⟨K,hK,hs⟩ := hshift
  refine ⟨2 * K * B^(1+δ), by positivity, ?_⟩
  filter_upwards [lower_bound P hp hd k, hT, eventually_gt_atTop 0] with n hn htn hn0
  let z := P.eval (n : ℤ)
  let a := ∏ j ∈ Icc n (n+l), j
  let b := (T.eval (n : ℤ)).natAbs
  have ha : 0 < a := prod_pos fun j hj => hn0.trans_le (mem_Icc.mp hj).1
  have hb : b ≠ 0 := Int.natAbs_ne_zero.mpr htn.1
  have hdv : (z * (z-k)).natAbs ∣ (a*b)^m := by
    obtain ⟨q,hq⟩ := hdiv
    have hh := congrArg (eval (n : ℤ)) hq
    rw [eval_pow, eval_mul, eval_interval, eval_mul, eval_mul, eval_sub, eval_C] at hh
    have hi := congrArg Int.natAbs hh
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul] at hi
    exact ⟨_, hi⟩
  let r := (∏ p ∈ a.primeFactors, p : ℕ)
  let s := (∏ p ∈ (z * (z-k)).natAbs.primeFactors, p : ℕ)
  have he : (s : ℝ) ≤ (r : ℝ) * (b : ℝ) := by
    exact_mod_cast (rad_transfer ha.ne' hb hdv)
  have hr : (s : ℝ) ≤ B * (r * (n : ℝ)^T.natDegree) := by
    refine (he.trans (mul_le_mul_of_nonneg_left htn.2 (by positivity))).trans_eq ?_
    ring
  calc
    _ ≤ 2 * (z : ℝ) := hn.2
    _ ≤ 2 * (K * (s : ℝ)^(1+δ)) := by gcongr; exact hs z hn.1
    _ ≤ 2 * (K * (B * (r * (n : ℝ)^T.natDegree))^(1+δ)) := by
      gcongr
    _ = 2 * K * B^(1+δ) * (r * (n : ℝ)^T.natDegree)^(1+δ) := by
      rw [Real.mul_rpow hB.le (by positivity)]
      ring
end E935

end

section

namespace E935

open scoped BigOperators

private def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma rad_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : rad a ≤ rad b := by
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    have hpa := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr
      ⟨hpa, (Nat.dvd_of_mem_primeFactors hp).trans h, hb⟩
  · intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_le

private lemma rad_mul_le (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    rad (x * y) ≤ rad x * rad y := by
  unfold rad
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma rad_le_self (n : ℕ) (hn : n ≠ 0) : rad n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

private lemma pairwise_of_sum (A B : ℕ) (hAB : A.Coprime B) :
    ({A, B, A + B} : Set ℕ).Pairwise Nat.Coprime :=
  OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1.pairwise_of_sum A B hAB

private theorem nat_shift (abc : ConstantABC) (s : ℕ) (hs : 0 < s)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℕ, 0 < A →
      ((A + s : ℕ) : ℝ) ≤ K * ((rad (A * (A + s)) : ℕ) : ℝ) ^ (1 + δ) := by
  obtain ⟨C, hC⟩ := abc δ hd
  let e : ℝ := 1 + δ
  let K : ℝ := (s : ℝ) * (|C| + 1) * (s : ℝ) ^ e
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have he : 0 < e := by dsimp [e]; linarith
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K, hK, fun A hA => ?_⟩
  let g := A.gcd s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hA
  have hgA : g ∣ A := Nat.gcd_dvd_left A s
  have hgs : g ∣ s := Nat.gcd_dvd_right A s
  have hgAs : g ∣ A + s := Nat.dvd_add hgA hgs
  have ha : 0 < A / g := Nat.div_pos (Nat.le_of_dvd hA hgA) hg
  have hb : 0 < s / g := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  have hc : 0 < (A + s) / g := Nat.div_pos (Nat.le_of_dvd (Nat.add_pos_left hA s) hgAs) hg
  have hab : (A / g).Coprime (s / g) := Nat.coprime_div_gcd_div_gcd hg
  have hsum : A / g + s / g = (A + s) / g := by
    rw [← Nat.add_div_of_dvd_right hgA]
  have hpair : ({A / g, s / g, (A + s) / g} : Set ℕ).Pairwise Nat.Coprime := by
    rw [← hsum]
    exact pairwise_of_sum _ _ hab
  have habc := hC (A / g) (s / g) ((A + s) / g) ha hb hc hpair hsum
  let R := rad (A * (A + s))
  let r := rad (A / g * (s / g) * ((A + s) / g))
  have hdivA : A / g ∣ A := Nat.div_dvd_of_dvd hgA
  have hdivs : s / g ∣ s := Nat.div_dvd_of_dvd hgs
  have hdivc : (A + s) / g ∣ A + s := Nat.div_dvd_of_dvd hgAs
  have hdivAC : (A / g) * ((A + s) / g) ∣ A * (A + s) := Nat.mul_dvd_mul hdivA hdivc
  have hR0 : A * (A + s) ≠ 0 := Nat.mul_ne_zero hA.ne' (Nat.add_pos_left hA s).ne'
  have hr_bound : r ≤ s * R := by
    have hrad_ac : rad ((A / g) * ((A + s) / g)) ≤ R := rad_le_of_dvd hR0 hdivAC
    have hrad_b : rad (s / g) ≤ s :=
      (rad_le_of_dvd hs.ne' hdivs).trans (rad_le_self s hs.ne')
    have hm : (A / g) * (s / g) * ((A + s) / g) =
        ((A / g) * ((A + s) / g)) * (s / g) := by ring
    rw [show r = rad (((A / g) * ((A + s) / g)) * (s / g)) by simp [r, hm]]
    calc
      rad (((A / g) * ((A + s) / g)) * (s / g))
          ≤ rad ((A / g) * ((A + s) / g)) * rad (s / g) :=
            rad_mul_le _ _ (Nat.mul_ne_zero ha.ne' hc.ne') hb.ne'
      _ ≤ R * s := Nat.mul_le_mul hrad_ac hrad_b
      _ = s * R := by ac_rfl
  have hrR : (r : ℝ) ≤ (s : ℝ) * R := by exact_mod_cast hr_bound
  have hr_nonneg : (0 : ℝ) ≤ r := by positivity
  have hpow : (r : ℝ) ^ e ≤ ((s : ℝ) * R) ^ e :=
    Real.rpow_le_rpow hr_nonneg hrR he.le
  have hC_le : C ≤ |C| + 1 := by
    have := le_abs_self C
    linarith
  have hrpow0 : (0 : ℝ) ≤ (r : ℝ) ^ e := Real.rpow_nonneg hr_nonneg _
  have habc' : (((A + s) / g : ℕ) : ℝ) < (|C| + 1) * (r : ℝ) ^ e := by
    calc
      (((A + s) / g : ℕ) : ℝ) < C * (r : ℝ) ^ e := by simpa [r, e, rad] using habc
      _ ≤ (|C| + 1) * (r : ℝ) ^ e := mul_le_mul_of_nonneg_right hC_le hrpow0
  have hg_le : g ≤ s := Nat.le_of_dvd hs hgs
  have hgR : (g : ℝ) ≤ s := by exact_mod_cast hg_le
  have hcR : (0 : ℝ) ≤ ((A + s) / g : ℕ) := by positivity
  have hgc : (A + s : ℕ) = g * ((A + s) / g) := (Nat.mul_div_cancel' hgAs).symm
  calc
    ((A + s : ℕ) : ℝ) = (g : ℝ) * (((A + s) / g : ℕ) : ℝ) := by exact_mod_cast hgc
    _ ≤ (s : ℝ) * (((A + s) / g : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hgR hcR
    _ ≤ (s : ℝ) * ((|C| + 1) * (r : ℝ) ^ e) := by
      gcongr
    _ ≤ (s : ℝ) * ((|C| + 1) * (((s : ℝ) * R) ^ e)) := by
      gcongr
    _ = K * (R : ℝ) ^ e := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      simp only [K]
      ring

theorem shift (abc : ConstantABC) (k : ℤ) (hk : k ≠ 0) (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℤ, k.natAbs < z →
      (z : ℝ) ≤ K *
        ((∏ p ∈ (z * (z - k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
  have hs : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  obtain ⟨K, hK, hshift⟩ := nat_shift abc k.natAbs hs δ hd
  refine ⟨K, hK, fun z hz => ?_⟩
  have hz0 : 0 < z := lt_of_le_of_lt (Int.natCast_nonneg _) hz
  have hzabs : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz0.le
  by_cases hk0 : 0 ≤ k
  · have hkabs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
    have hdiff : 0 < z - k := by omega
    have hdiffabs : ((z - k).natAbs : ℤ) = z - k := Int.natAbs_of_nonneg hdiff.le
    have hsum : (z - k).natAbs + k.natAbs = z.natAbs := by
      omega
    have hA : 0 < (z - k).natAbs := Int.natAbs_pos.mpr (by omega)
    have h := hshift (z - k).natAbs hA
    rw [hsum] at h
    calc
      (z : ℝ) = (z.natAbs : ℝ) := by
        simpa using congrArg (fun x : ℤ => (x : ℝ)) hzabs.symm
      _ ≤ K * ((rad ((z - k).natAbs * z.natAbs) : ℕ) : ℝ) ^ (1 + δ) := h
      _ = K * ((∏ p ∈ (z * (z - k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
        rw [Int.natAbs_mul]
        simp only [rad, mul_comm]
  · have hkneg : k < 0 := lt_of_not_ge hk0
    have hsum : z.natAbs + k.natAbs = (z - k).natAbs := by
      have hnegabs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hkneg.le
      have hdiff : 0 ≤ z - k := by omega
      have hdiffabs : ((z - k).natAbs : ℤ) = z - k := Int.natAbs_of_nonneg hdiff
      omega
    have h := hshift z.natAbs (Int.natAbs_pos.mpr (by omega))
    rw [hsum] at h
    calc
      (z : ℝ) ≤ ((z - k).natAbs : ℕ) := by
        have hdiffabs : ((z - k).natAbs : ℤ) = z - k :=
          Int.natAbs_of_nonneg (show 0 ≤ z - k by omega)
        rw [show (((z - k).natAbs : ℕ) : ℝ) = (z - k : ℤ) by
          simpa using congrArg (fun x : ℤ => (x : ℝ)) hdiffabs]
        exact_mod_cast (show z ≤ z - k by omega)
      _ ≤ K * ((rad (z.natAbs * (z - k).natAbs) : ℕ) : ℝ) ^ (1 + δ) := h
      _ = K * ((∏ p ∈ (z * (z - k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
        rw [Int.natAbs_mul]
        simp only [rad]

end E935

end

section

open Filter
open scoped BigOperators

namespace E935

private lemma interval_product_le (l n : ℕ) (hn : l ≤ n) :
    ∏ m ∈ Finset.Icc n (n + l), m ≤ (2 * n) ^ (l + 1) := by
  calc
    ∏ m ∈ Finset.Icc n (n + l), m ≤ ∏ _m ∈ Finset.Icc n (n + l), (2 * n) := by
      gcongr with m hm
      have hm' := (Finset.mem_Icc.mp hm).2
      omega
    _ = (2 * n) ^ (l + 1) := by
      rw [Finset.prod_const, Nat.card_Icc]
      congr 1
      omega

theorem finish (l D t : ℕ) (hl : 1 ≤ l) (ht : t + l ≤ D)
    (h : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^D ≤ K * (((∏ p ∈ (∏ m ∈ Finset.Icc n (n+l), m).primeFactors,
        p : ℕ) : ℝ) * (n : ℝ)^t) ^ (1+δ))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + l), m) : ℕ) : ℝ) <
        (n : ℝ) ^ (2 + ε) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((t : ℝ) + l) / ε)
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have hgap : 2 * ((t : ℝ) + l) < ε * (N + 1) := by
    apply (div_lt_iff₀ he).mp at hN
    linarith
  obtain ⟨K, hK, hABC⟩ := h (1 / (N + 1 : ℝ)) (by positivity)
  let A : ℕ := 2 * ((l + 1) * (N + 2))
  let C : ℝ := K ^ (2 * (N + 1)) * 2 ^ A
  let g : ℝ := ε * (N + 2) - 2 * ((t : ℝ) + l)
  have hg : 0 < g := by
    dsimp [g]
    have : ε * (N + 1) < ε * (N + 2) := by
      gcongr
      norm_num
    linarith
  have hC : 0 < C := by dsimp [C]; positivity
  let cutoff : ℕ := ⌈C ^ (1 / g)⌉₊ + 1
  filter_upwards [hABC, eventually_ge_atTop (max (max l 1) cutoff)] with n habc hn
  have hnbase : max l 1 ≤ n := le_trans (le_max_left _ _) hn
  have hncut : cutoff ≤ n := le_trans (le_max_right _ _) hn
  have hnl : l ≤ n := le_trans (le_max_left _ _) hnbase
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnbase
  have hroot : C ^ (1 / g) < (n : ℝ) := by
    have hceil : C ^ (1 / g) ≤ (⌈C ^ (1 / g)⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : ((⌈C ^ (1 / g)⌉₊ : ℕ) : ℝ) < n := by
      exact_mod_cast (show ⌈C ^ (1 / g)⌉₊ < n by
        dsimp [cutoff] at hncut
        omega)
    exact hceil.trans_lt hcast
  have hCn : C < (n : ℝ) ^ g := by
    have hp := Real.rpow_lt_rpow (by positivity : 0 ≤ C ^ (1 / g)) hroot hg
    calc
      C = (C ^ (1 / g)) ^ g := by
        rw [← Real.rpow_mul hC.le]
        congr 1
        field_simp
        rw [Real.rpow_one]
      _ < (n : ℝ) ^ g := hp
  set M : ℕ := ∏ m ∈ Finset.Icc n (n + l), m with hM
  set R : ℕ := ∏ p ∈ M.primeFactors, p with hR
  set Q : ℕ := Erdos367.B 2 M with hQ
  have hM0 : 0 < M := by
    rw [hM]
    exact Finset.prod_pos fun m hm => lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp hm).1
  have hR0 : 0 < R := by
    rw [hR]
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hQR : Q * R ^ 2 ≤ M ^ 2 := by
    rw [hQ, hR]
    exact OMA.proved_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R1_H2 M hM0
  have hMle : M ≤ (2 * n) ^ (l + 1) := by
    rw [hM]
    exact interval_product_le l n hnl
  change (n : ℝ)^D ≤ K * (((R : ℕ) : ℝ) * (n : ℝ)^t) ^
    (1 + 1 / ((N : ℝ) + 1)) at habc
  have hrbase : 0 ≤ (R : ℝ) * (n : ℝ)^t := by positivity
  have hrpow :
      ((((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (1 + 1 / ((N : ℝ) + 1))) ^ (N + 1) =
        (((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (N + 2) := by
    have hexp : (1 + 1 / ((N : ℝ) + 1)) * ((N + 1 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrbase]
    rw [hexp, Real.rpow_natCast]
  have habcpow :
      (n : ℝ) ^ (D * (N + 1)) ≤
        K ^ (N + 1) * (((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (N + 2) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)^D) habc (N + 1)
    rw [mul_pow, hrpow] at hp
    rwa [← pow_mul] at hp
  have hQRr : (Q : ℝ) * (R : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by exact_mod_cast hQR
  have hQRpow :
      (Q : ℝ) ^ (N + 2) * (R : ℝ) ^ (2 * (N + 2)) ≤
        (M : ℝ) ^ (2 * (N + 2)) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (Q : ℝ) * (R : ℝ)^2) hQRr (N + 2)
    calc
      (Q : ℝ) ^ (N + 2) * (R : ℝ) ^ (2 * (N + 2)) =
          ((Q : ℝ) * (R : ℝ)^2) ^ (N + 2) := by
            rw [mul_pow, ← pow_mul]
      _ ≤ ((M : ℝ)^2) ^ (N + 2) := hp
      _ = (M : ℝ) ^ (2 * (N + 2)) := by rw [pow_mul]
  have habc2 :
      (n : ℝ) ^ (2 * (D * (N + 1))) ≤
        K ^ (2 * (N + 1)) * (R : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) ^ (D * (N + 1))) habcpow 2
    calc
      (n : ℝ) ^ (2 * (D * (N + 1))) = ((n : ℝ) ^ (D * (N + 1)))^2 := by
        rw [mul_comm 2, pow_mul]
      _ ≤ (K ^ (N + 1) * (((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (N + 2))^2 := hp
      _ = K ^ (2 * (N + 1)) * (R : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by
        simp only [mul_pow, pow_mul]
        ring
  have hcombo :
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
        K ^ (2 * (N + 1)) * (M : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by
    calc
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
          (Q : ℝ) ^ (N + 2) *
            (K ^ (2 * (N + 1)) * (R : ℝ) ^ (2 * (N + 2)) *
              (n : ℝ) ^ (2 * (t * (N + 2)))) := by gcongr
      _ = K ^ (2 * (N + 1)) *
          ((Q : ℝ) ^ (N + 2) * (R : ℝ) ^ (2 * (N + 2))) *
            (n : ℝ) ^ (2 * (t * (N + 2))) := by ring
      _ ≤ K ^ (2 * (N + 1)) * (M : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by gcongr
  have hMler : (M : ℝ) ≤ (2 * (n : ℝ)) ^ (l + 1) := by
    exact_mod_cast hMle
  have htwo :
      (((2 : ℝ) * n) ^ (l + 1)) ^ (2 * (N + 2)) =
        2 ^ A * (n : ℝ) ^ A := by
    have hexp : (l + 1) * (2 * (N + 2)) = A := by
      dsimp [A]
      ring
    rw [← pow_mul, hexp, mul_pow]
  have hcombobound :
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
        C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by
    calc
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
          K ^ (2 * (N + 1)) * (M : ℝ) ^ (2 * (N + 2)) *
            (n : ℝ) ^ (2 * (t * (N + 2))) := hcombo
      _ ≤ K ^ (2 * (N + 1)) *
          (((2 : ℝ) * n) ^ (l + 1)) ^ (2 * (N + 2)) *
            (n : ℝ) ^ (2 * (t * (N + 2))) := by gcongr
      _ = C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by
        rw [htwo, pow_add]
        dsimp [C]
        ring
  change (Q : ℝ) < (n : ℝ) ^ (2 + ε)
  by_contra hc
  push Not at hc
  have hcpow :
      (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ)) ≤ (Q : ℝ) ^ (N + 2) := by
    have hxpow : 0 ≤ (n : ℝ) ^ (2 + ε) := Real.rpow_nonneg (by positivity) _
    have hp := pow_le_pow_left₀ hxpow hc (N + 2)
    calc
      (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ)) =
          ((n : ℝ) ^ (2 + ε)) ^ (N + 2) := by
            simpa using Real.rpow_mul_natCast (show 0 ≤ (n : ℝ) by positivity) (2 + ε) (N + 2)
      _ ≤ (Q : ℝ) ^ (N + 2) := hp
  have hlower :
      (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ)) ≤
        (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right hcpow (by positivity)
  have hexp :
      ((A + 2 * (t * (N + 2)) : ℕ) : ℝ) + g ≤
        (2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ) := by
    have ht' : (t : ℝ) + l ≤ D := by exact_mod_cast ht
    dsimp [A, g]
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ D - (t + l) by linarith)
      (show (0 : ℝ) ≤ N + 1 by positivity)]
  have hbase : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpower :
      (n : ℝ) ^ (((A + 2 * (t * (N + 2)) : ℕ) : ℝ) + g) ≤
        (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hbad :
      (n : ℝ) ^ (A + 2 * (t * (N + 2))) * (n : ℝ) ^ g ≤
        C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by
    calc
      (n : ℝ) ^ (A + 2 * (t * (N + 2))) * (n : ℝ) ^ g =
          (n : ℝ) ^ (((A + 2 * (t * (N + 2)) : ℕ) : ℝ) + g) := by
            rw [Real.rpow_add (by positivity), Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ)) := hpower
      _ ≤ (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) := hlower
      _ ≤ C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := hcombobound
  have hcancel : (n : ℝ) ^ g ≤ C := by
    have hfac : 0 < (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by positivity
    apply (mul_le_mul_iff_left₀ hfac).mp
    simpa [mul_comm] using hbad
  exact (not_le_of_gt hCn) hcancel

end E935

end

section
/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.

Adapted from `FcProofs/Erdos935.lean` at commit
03e17cd05ef4d72abf00c889294efcfe9feb0d5f.
-/

/-!
# Erdős Problem 935, part ii

This is Daniel Veljjanoski's Pell-equation proof of the second part of
Erdős Problem 935, adapted to the local standalone definition of
`Erdos367.B`.

Starting from a solution of `x^2 = 8*y^2 + 1`, cubing `x + y*sqrt 8`
gives another solution while increasing the power of 3 dividing `x`.
For `n = x - 1`, the powerful number
`8*y^2 * 3^(k+1)` divides `n*(n+1)*(n+2)`.  Its size forces the required
ratio to be arbitrarily large.
-/

open Filter

namespace Erdos935Proof

/-- A product of two nonzero powerful numbers is powerful. -/
theorem factorization_mul_ne_one {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : ∀ p, a.factorization p ≠ 1) (hb1 : ∀ p, b.factorization p ≠ 1) (p : ℕ) :
    (a * b).factorization p ≠ 1 := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  have := ha1 p
  have := hb1 p
  omega

/-- A `k`-th power with `k ≥ 2` is powerful. -/
theorem factorization_pow_ne_one (a : ℕ) {k : ℕ} (hk : 2 ≤ k) (p : ℕ) :
    (a ^ k).factorization p ≠ 1 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  intro h
  have := Nat.eq_one_of_mul_eq_one_right h
  omega

/-- A powerful divisor `d` of `N ≠ 0` is at most the powerful part of `N`. -/
theorem le_B_two {d N : ℕ} (hN : N ≠ 0) (hdN : d ∣ N) (hd : ∀ p, d.factorization p ≠ 1) :
    d ≤ Erdos367.B 2 N := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hN hdN
  have hle := (Nat.factorization_le_iff_dvd hd0 hN).2 hdN
  calc d = ∏ p ∈ d.factorization.support, p ^ d.factorization p :=
        (Nat.prod_factorization_pow_eq_self hd0).symm
    _ ≤ ∏ p ∈ d.factorization.support, p ^ N.factorization p :=
        Finset.prod_le_prod fun p hp ↦
          Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors (by simpa using hp)) (hle p)
    _ ≤ Erdos367.B 2 N := by
        unfold Erdos367.B
        refine Finset.prod_le_prod_of_subset_of_one_le (fun p hp ↦ ?_) fun p hp _ ↦ ?_
        · have h1 := hd p
          have h2 := hle p
          rw [Finsupp.mem_support_iff] at hp
          rw [Finset.mem_filter, Finsupp.mem_support_iff]
          omega
        · exact Nat.one_le_pow _ _
            (Nat.pos_of_mem_primeFactors (by simpa using (Finset.mem_filter.1 hp).1))

/-- Solutions of `x^2 = 8*y^2 + 1` with `3^(k+1) ∣ x` and `y > k`. -/
theorem exists_pell (k : ℕ) :
    ∃ x y : ℕ, x ^ 2 = 8 * y ^ 2 + 1 ∧ 3 ^ (k + 1) ∣ x ∧ k < y := by
  induction k with
  | zero => exact ⟨3, 1, by norm_num, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨x, y, h, hx, hy⟩ := ih
    refine ⟨x * (x ^ 2 + 24 * y ^ 2), y * (3 * x ^ 2 + 8 * y ^ 2), ?_, ?_, ?_⟩
    · have hz : (x : ℤ) ^ 2 = 8 * (y : ℤ) ^ 2 + 1 := by exact_mod_cast h
      have : ((x : ℤ) * (x ^ 2 + 24 * y ^ 2)) ^ 2 =
          8 * ((y : ℤ) * (3 * x ^ 2 + 8 * y ^ 2)) ^ 2 + 1 := by
        linear_combination (((x : ℤ) ^ 2 - 8 * y ^ 2) ^ 2 +
          ((x : ℤ) ^ 2 - 8 * y ^ 2) + 1) * hz
      exact_mod_cast this
    · have h3 : 3 ∣ x := (dvd_pow_self 3 k.succ_ne_zero).trans hx
      rw [pow_succ]
      exact mul_dvd_mul hx
        (Nat.dvd_add (dvd_pow h3 two_ne_zero) (Dvd.dvd.mul_right (by norm_num) _))
    · have hy2 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h8 : 8 ≤ 3 * x ^ 2 + 8 * y ^ 2 := by omega
      exact (by omega : k + 1 < y * 8).trans_le (Nat.mul_le_mul_left y h8)

/-- For `ℓ ≥ 2`, the powerful part of `n(n+1)…(n+ℓ)`, divided by `n²`,
is unbounded. -/
theorem parts_ii : ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
    C * (n : ℝ) ^ 2 < ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) := by
  intro ℓ hℓ C
  rw [frequently_atTop]
  intro N
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 3)
  obtain ⟨x, y, h, hx, hy⟩ := exists_pell (N + K + 1)
  have hyx : y < x := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  have hn2 : 2 ^ 3 * y ^ 2 = n * (n + 2) := by nlinarith [h]
  have hsub : ({n, n + 1, n + 2} : Finset ℕ) ⊆ Finset.Icc n (n + ℓ) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_Icc]
    omega
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun m : ℕ ↦ m) hsub
  rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton] at hprod
  have hdvd : 2 ^ 3 * y ^ 2 * 3 ^ (N + K + 2) ∣ ∏ m ∈ Finset.Icc n (n + ℓ), m := by
    refine dvd_trans ?_ hprod
    rw [hn2]
    calc n * (n + 2) * 3 ^ (N + K + 2) ∣ n * (n + 2) * (n + 1) := mul_dvd_mul_left _ hx
      _ = n * ((n + 1) * (n + 2)) := by ring
  have hP : ∏ m ∈ Finset.Icc n (n + ℓ), m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega
  have hy0 : y ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
  have hpow : ∀ p, (2 ^ 3 * y ^ 2 * 3 ^ (N + K + 2)).factorization p ≠ 1 :=
    factorization_mul_ne_one (mul_ne_zero (by norm_num) hy0) (by positivity)
      (factorization_mul_ne_one (by norm_num) hy0
        (factorization_pow_ne_one 2 (by norm_num)) (factorization_pow_ne_one y le_rfl))
      (factorization_pow_ne_one 3 (by omega))
  have hB := le_B_two hP hdvd hpow
  refine ⟨n, by omega, ?_⟩
  have hd : ((2 ^ 3 * y ^ 2 * 3 ^ (N + K + 2) : ℕ) : ℝ) =
      n * (n + 2) * 3 ^ (N + K + 2) := by
    rw [hn2]
    push_cast
    ring
  have hK' : C < 3 ^ (N + K + 2) := hK.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h3 : (0 : ℝ) < 3 ^ (N + K + 2) := by positivity
  calc C * (n : ℝ) ^ 2 < 3 ^ (N + K + 2) * (n : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hK' (pow_pos (by linarith) 2)
    _ ≤ n * (n + 2) * 3 ^ (N + K + 2) := by nlinarith
    _ = ((2 ^ 3 * y ^ 2 * 3 ^ (N + K + 2) : ℕ) : ℝ) := hd.symm
    _ ≤ _ := by exact_mod_cast hB


end Erdos935Proof

end

-- OpenAI, The abc conjecture, 11 December 2026
-- https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean
namespace Results
theorem abcBound : ConstantABC := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
theorem consecutivePowerfulPart : (∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1)) atTop (nhds 0)) := ABCConsequences.consecutivePowerfulPart abcBound
end Results

namespace Erdos935.erdos_935.parts

theorem i : ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) := by
  intro ε he l hl
  obtain ⟨P,T,k,m,ht,hk,hp,hd,hdeg,hdiv⟩ :=
    E935.extract_certificate E935.covering l
  exact E935.finish l P.natDegree T.natDegree hl hdeg (fun δ hδ =>
    E935.transfer l P T k m ht hp hd hdiv δ hδ
      (E935.shift Results.abcBound k hk δ hδ)) ε he

theorem ii : ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
    C * (n : ℝ) ^ 2 < ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) :=
  Erdos935Proof.parts_ii

theorem iii : ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) /
      (n : ℝ) ^ (ℓ + 1)) atTop (nhds 0) :=
  Results.consecutivePowerfulPart

end Erdos935.erdos_935.parts
