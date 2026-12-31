module

public import PCoeff.FabricDecode
public import PCoeff.FabricInside
public import PCoeff.FabricShift

/-! # Recoding intertwines every horizontal motion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X}


theorem horizontal (E : PMix.Zip.Chart H P d B.row B.w B.z)
    (hd : 0 < d) (hs : d ≤ B.d) (t : ℝ) (q : B.Points) :
    B.decode P (B.H.move t q) = H.move t (B.decode P q) := by
  refine long_steps hd ?_ t q
  intro p a ha
  obtain ⟨i,u,hu,y,hy,rfl⟩ := B.full p
  rw [B.draw_put E (B.inside hu)]
  have h₁ : a ∈ Ioc 0 B.d := ⟨ha.1,ha.2.trans hs⟩
  have h₂ : a ∈ Icc 0 B.d := ⟨ha.1.le,h₁.2⟩
  have h₃ : a ∈ Icc 0 d := ⟨ha.1.le,ha.2⟩
  rcases lt_or_ge y (B.high i) with h|h
  · have h' : y ∈ Ico 0 (B.high i) := ⟨hy.1,h⟩
    rw [chart_shift_low B.chart h₂ (B.room.wide i) hu h',
      B.draw_put E (B.near_left hu h₁ h'),chart_shift_low E h₃ (hs.trans (B.room.wide i)) hu h']
  have h' : y ∈ Ico (B.high i) (B.r i) := ⟨h,hy.2⟩
  rw [chart_shift_high B.chart h₂ (B.room.wide i) hu h',
    B.draw_put E (B.near_right hu h₁ h'),chart_shift_high E h₃ (hs.trans (B.room.wide i)) hu h']

end Sheet

end Fabric

end PMix.Fixed
