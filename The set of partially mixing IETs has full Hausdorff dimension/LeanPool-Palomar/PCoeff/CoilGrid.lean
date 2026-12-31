module

public import PCoeff.CoilKeep

/-! # Induction on the integral grid by unit vectors -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}

open PMix.Fixed.RankBand.Relay PMix.Window

open PMix.Fixed.RankBand RankBand.Relay.Loft PMix.Fixed.Absolute.Frame
variable {E : Arrow (Fin k)} {H I : Matrix (Fin k) (Fin k) ℝ}


theorem grid_induct {P₀ : (Fin k → ℝ) → Prop}
    (h₀ : P₀ 0) (ha : ∀ i, P₀ (Pi.single i 1))
    (h₁ : ∀ x y, P₀ x → P₀ y → P₀ (x+y)) (h₂ : ∀ x, P₀ x → P₀ (-x))
    (hv : Grid v) : P₀ v := by
  have hn (x) (hx : P₀ x) (n : ℕ) : P₀ (n • x) := by
    induction n with
    | zero => rwa [zero_smul]
    | succ n ih => rw [succ_nsmul]; exact h₁ _ _ ih hx
  have hi (i : Fin k) (n : ℤ) : P₀ (Pi.single i (n:ℝ)) := by
    have hh (m : ℕ) : P₀ (Pi.single i (m:ℝ)) := by
      have he : Pi.single i (m:ℝ) = m • (Pi.single i 1 : Fin k → ℝ) := by
        funext j
        by_cases h : j = i <;> simp [h,nsmul_eq_mul]
      rw [he]
      exact hn _ (ha i) m
    cases n with
    | ofNat m => simpa using hh m
    | negSucc n =>
      have he : Pi.single i ((Int.negSucc n : ℤ):ℝ) =
          -(Pi.single i ((n+1:ℕ):ℝ) : Fin k → ℝ) := by
        funext j
        by_cases h : j = i <;> simp [h]
      rw [he]
      exact h₂ _ (hh _)
  obtain ⟨a,rfl⟩ := hv
  have hs (S : Finset (Fin k)) : P₀ (∑ i ∈ S, Pi.single i (a i : ℝ)) := by
    induction S using Finset.induction_on with
    | empty => rwa [Finset.sum_empty]
    | @insert i S h ih => rw [Finset.sum_insert h]; exact h₁ _ _ (hi _ _) ih
  have he : (∑ i, Pi.single i (a i : ℝ)) = integerRow a := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,integerRow]
  rw [← he]
  exact hs _

end Coil
end Hinge
end Prism
end PMix.Fixed
