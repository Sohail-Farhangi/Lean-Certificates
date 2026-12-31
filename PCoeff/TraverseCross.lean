module

public import PCoeff.TraversePair
public import PCoeff.MosaicRail

/-! # Allowed transitions at a long last-top interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


open Mosaic

theorem cross_volume (hp : p.Valid) (hx : ∀ i, 0 < x i) (i j : Fin k) :
    volume.real (cross p x i j) = volume.real (piece p.bottom x i ∩ piece p.top x j) := by
  have ht : cross p x i j = (· + p.jump x i) ⁻¹' (piece p.bottom x i ∩ piece p.top x j) := by
    ext a
    have he : a ∈ piece p.top x i ↔ a+p.jump x i ∈ piece p.bottom x i := by
      simp only [piece,mem_Ico,Rows.jump]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [cross,mem_inter_iff,mem_preimage,mem_preimage,mem_inter_iff,← he]
    exact and_congr_right fun hi ↦ by rw [hp.iet_apply hx hi,Rows.jump]
  rw [measureReal_def,measureReal_def,ht,measure_preimage_add_right]

theorem on_rail (h : Rail p w) (_hx : ∀ i, 0 < x i) (ha : a ∈ base x)
    (hl : position p.top x w ≤ a) : a ∈ piece p.top x w :=
  ⟨hl,by rw [h.last_eq]; exact ha.2⟩

theorem via_rail (h : Rail p w) (hx : ∀ i, 0 < x i)
    (hw : position p.top x w ≤ x w) (ha : a ∈ cross p x i j) :
    i = w ∨ j = w := by
  by_cases hi : i = w
  · exact Or.inl hi
  have hd := (h.bottom_le hx hi).trans (arrives h.ok hx ha.1).1
  have he := on_rail h hx (h.ok.iet_mem hx ha.1) (hw.trans hd)
  exact Or.inr (piece_unique hx ha.2 he (h.ok.2.2 j).1 (h.ok.2.2 w).1)

end Traverse
end PMix.Fixed
