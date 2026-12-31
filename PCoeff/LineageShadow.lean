module

public import PCoeff.LineageDual

/-! # The height prescribed by the past obeys the dual recursion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)

open PMix.Fixed PMix.Fixed.Tape PMix.Fixed.Beds
variable {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}


def shadow (u : U.Cell) := Suspend.height U.ch.row (U.chart u).z

theorem shadow_cont : Continuous U.shadow :=
  (Suspend.row U.ch.row).continuous_of_finiteDimensional.comp U.cont_z

theorem shadow_pos (u : U.Cell) (i) : 0 < U.shadow u i :=
  (U.ch.cut.pos_inv U.ch.L).1.trans_le
    (source_floor U.ch.cut U.ch.standard (U.chart u).rear i)

theorem shadow_unit (u : U.Cell) : total (U.shadow u) = 1 :=
  (Suspend.total_eq U.ch.row (U.chart u).z).symm.trans
    (source_base U.ch.cut U.ch.standard (U.chart u).rear).2

theorem shadow_simple (u : U.Cell) : U.shadow u ∈ simplex (n+2) :=
  ⟨fun i ↦ (U.shadow_pos u i).le,U.shadow_unit u⟩

theorem undo_shadow (u : U.Cell) :
    Suspend.total U.ch.row (Suspend.undo (U.pulse u.2.2.1) (U.chart u).z) =
      total (U.shadow u ᵥ* U.mat u.2.2.1) := by
  rw [Suspend.total_eq,pulse,Suspend.undo_height (U.ch.cut.loop (U.label u.2.2.1).word)
    U.ch.standard.1]
  rfl

theorem shadow_pass {u v : U.Cell} (h : U.Link u v) (h₀ : u.2.2.1 = u.2.2.2 0) :
    U.shadow v = ray (U.mat u.2.2.1) (U.shadow u) := by
  rw [shadow,U.chart_pass h h₀,Suspend.act,Suspend.unitVec,U.undo_shadow,ray_eq]
  change Suspend.row U.ch.row (_ • _) = _
  rw [map_smul]
  exact congrArg (fun z ↦ (total (U.shadow u ᵥ* U.mat u.2.2.1))⁻¹ • z)
    (Suspend.undo_height (U.ch.cut.loop (U.label u.2.2.1).word) U.ch.standard.1 _)

end Atlas

end PMix.Lineage
