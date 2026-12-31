module

public import PCoeff.KeelMute

/-! # Width coefficients on short horizontal segments in either direction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed







namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Keel
variable {l : Fin k} {N : ℕ}


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem horizontal_pos (Z : Floor W p x z d P) (hd : 0 < d)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.H.move s (P (L p x i+u) y) = P (L p x j+v) b)
    (hi : i ≠ l) (hs : s ∈ Icc 0 (x l)) : Mute x l (u+s-v) := by
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ x ⟨i,Finset.mem_univ i⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((u+s)/x o)
  have hr : Here p z i (y-L p z i) := by rw [Here,add_sub_cancel,← height_roof]; assumption
  have ht : Here p z j (b-L p z j) := by rw [Here,add_sub_cancel,← height_roof]; assumption
  obtain ⟨U,hU,h⟩ := read Z hd (fun j ↦ ho j (Finset.mem_univ j)) hr ht hu hv
    (by simpa only [cell,add_sub_cancel] using he)
    (add_nonneg hu.1 hs.1) ((div_lt_iff₀ (Z.widths o)).mp hn) (Or.inl hi) hs.2
  rw [h,add_sub_cancel_right]
  exact Mute.span hU

theorem horizontal (Z : Floor W p x z d P) (hd : 0 < d)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.H.move s (P (L p x i+u) y) = P (L p x j+v) b)
    (hi : i ≠ l) (hj : j ≠ l) (hs : |s| ≤ x l) : Mute x l (u+s-v) := by
  rcases le_total 0 s with h|h
  · exact horizontal_pos Z hd hu hv hy hb he hi ⟨h,(abs_le.mp hs).2⟩
  have he' : W.H.move (-s) (P (L p x j+v) b) = P (L p x i+u) y := by
    rw [← he,← W.H.add,add_neg_cancel,W.H.zero]
  rw [show u+s-v = -(v + -s -u) by ring]
  exact (horizontal_pos Z hd hv hu hb hy he' hj
    ⟨neg_nonneg.mpr h,neg_le.mp (abs_le.mp hs).1⟩).neg

end Keel
end Riding
end Defect
end PMix.Fixed
