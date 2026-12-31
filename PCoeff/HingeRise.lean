module

public import PCoeff.HingeMoves

/-! # A separated price for long loops with a positive suspension sum -/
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


variable {y : Fin k → ℝ}
open Speed

theorem Loop.paid (L : Loop p i w) (h : Walk p l p) (hn : l ≠ [])
    (hw : Widths l x y) (hz : product ℝ l *ᵥ z ∈ cone p)
    (hs : 0 < ∑ j, z j) (b : List (Arrow (Fin k))) :
    final b 1 w * (x w - x i) ≤ (Speed.length (b++l) - Speed.length b) * x i := by
  induction l generalizing b x with
  | nil => contradiction
  | cons e l ih =>
    have hp := hw.positive
    rcases le_or_gt (x w) (x i) with hx|hx
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
        ((final_tall (tall_one _) b).pos w).le (sub_nonpos.mpr hx))
        (mul_nonneg (sub_nonneg.mpr (length_mono _ _)) (hp _).le)
    obtain ⟨m,h₀,h₁⟩ := hw
    cases h with
    | cons he h =>
      obtain ⟨rfl,rfl⟩ := L.choice he h₀ hx
      rw [show product ℝ (arrow i w::l) =
        (arrow i w).matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hz
      have hl : l ≠ [] := by
        intro heq
        subst l
        simp [product] at hz
        exact hs.not_ge (L.nonpos hz)
      have hh := ih h hl h₁ (cone_step (signed L.step L.valid _) hz) (b++[arrow i w])
      have ht : final (b++[arrow i w]) 1 w = final b 1 w := by
        rw [final_append,final_cons,final_nil]
        exact gain_other _ _ L.ne.symm
      have hr : Speed.length (b++[arrow i w]) = Speed.length b + final b 1 w := by
        simp only [Speed.length,final_append,final_cons,final_nil,gain_sum]; rfl
      rw [ht,hr,List.append_assoc,h₀.2.2.2 i L.ne] at hh
      have hm : m w = x w - x i := h₀.2.2.1
      rw [hm] at hh
      change final b 1 w * (x w - x i) ≤ (Speed.length (b++([arrow i w]++l)) -
        Speed.length b) * x i
      linarith only [hh]

end Hinge

end Prism
end PMix.Fixed
