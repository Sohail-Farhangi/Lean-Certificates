module

public import PCoeff.FabricDiagonal
public import PCoeff.SpotFree

/-! # Applying the graph law at a split point of a full class -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


theorem nonflat (C : Channeled π) (h : Full π) : ¬Order.Flat C.row := by
  intro hf
  have hh : lengths π false hasPM ⊆ exceptional C.row C.L C.R := by
    intro y hy
    exact flat_except C.cut C.standard hf C.earlier hy.1
      (by rw [PMix.Fixed.Order.initial_iet]; exact hy.2.2)
  obtain ⟨δ,hδ,hδ',hm⟩ := C.cut.ex_dim
  have ht := (dimH_mono hh).trans hm
  rw [h] at ht
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ'.le),ENNReal.toReal_natCast] at hl
  change ambient k ≤ _ at hl
  linarith

theorem graph_law (X : Spot C) (h : Full π) (hf : X.free)
    {ν : Measure (X.sheet.Points × X.sheet.Points)} [IsFiniteMeasure ν]
    (hp : ∀ a, MeasurePreserving (Prod.map (X.sheet.H.move a) (X.sheet.H.move a)) ν ν)
    (vp : ∀ b, MeasurePreserving (Prod.map (X.sheet.V.move b) (X.sheet.V.move b)) ν ν)
    {F : ℕ → X.sheet.Points → X.sheet.Points} (hm : ∀ n, Measurable (F n))
    (hc : ∀ᵐ p ∂ν, ∃ n, p.2 = F n p.1) :
    ∀ᵐ p ∂ν, p.1 = p.2 :=
  X.sheet.graph_law (nonflat C h) hf (C.zone.1 X.w X.front) hp vp hm hc

end Spot

end Peak.Channeled

end PMix.Fixed
