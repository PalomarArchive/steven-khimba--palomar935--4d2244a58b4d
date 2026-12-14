module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Erdős Problem 935

For positive N, B 2 N retains the full prime powers with exponent at least two.
Take N to be the product of the ℓ + 1 integers from n through n + ℓ.
For fixed ℓ ≥ 1 and every ε > 0, this divisor is eventually below n^(2+ε).
For fixed ℓ ≥ 2 its ratio to n² is unbounded on every tail, while its ratio
to n^(ℓ+1) tends to zero.
-/

@[expose] public section

noncomputable def Erdos367.B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

open Filter
namespace Erdos935.erdos_935.parts

theorem i : ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) := by
  sorry

theorem ii : ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
    C * (n : ℝ) ^ 2 < ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) := by
  sorry

theorem iii : ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
    (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) /
      (n : ℝ) ^ (ℓ + 1)) atTop (nhds 0) := by
  sorry

end Erdos935.erdos_935.parts
