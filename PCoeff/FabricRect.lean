module

public import PCoeff.FabricRotate
public import PCoeff.FabricFiber
public import PCoeff.TriadMesh

/-! # The countable action and its rectangular switches -/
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

open PMix.Sectors.Motion Defect
variable {s v : ℝ}


abbrev action := run (motions B.H B.V B.field)
abbrev east := Motion.horizontal B.H B.V B.field
abbrev north := Motion.vertical B.H B.V B.field
theorem shifts : Moves B.action := run_moves _

def rect (t : PMix.Sectors.Boxes B.radius) := B.turnAt t.1.val t.2.val

theorem rect_rest (t : PMix.Sectors.Boxes B.radius) (a : B.Points)
    (h : ∀ p : Corner B.radius, a ∈ B.fiber p → ¬ covers t p) : B.rect t a = a := by
  by_contra hn
  have hc := (B.turn_ne _ _ _).mp hn
  have hs : (t.1.val:ℝ) ∈ Ioc 0 B.d := ⟨t.1.property.1,t.1.property.2⟩
  have ht : (t.2.val:ℝ) ∈ Ioc 0 B.d := ⟨t.2.property.1,t.2.property.2⟩
  obtain ⟨i,u,hu,y,hy,rfl⟩ := B.full a
  obtain ⟨hi,hu',hy'⟩ := B.room.locate_box B.floor hs ht hu hy hc
  have hv : y-B.high i < (t.2.val:ℝ) := by
    exact (sub_lt_iff_lt_add').mpr hy'.2
  let p : Corner B.radius := (⟨u,hu.1,hu'.trans_le hs.2⟩,
    ⟨y-B.high i,sub_nonneg.mpr hy'.1,hv.trans_le ht.2⟩)
  exact h p ⟨i,hi,by simp [p,knot]⟩ ⟨hu',hv⟩

theorem rect_on (t : PMix.Sectors.Boxes B.radius) (p : Corner B.radius)
    (h : covers t p) (hi : i ≠ B.b) :
    B.rect t (B.knot i p.1.val p.2.val) =
      B.knot (B.left (B.other.symm i)) p.1.val p.2.val := by
  have he : B.other.symm i ≠ B.b :=
    fun h' ↦ hi ((B.other.symm_apply_eq.mp h').trans B.other_last)
  simpa only [rect,Equiv.apply_symm_apply] using
    B.rotate he (s:=t.1.val) (t:=t.2.val) ⟨t.1.property.1,t.1.property.2⟩
      ⟨t.2.property.1,t.2.property.2⟩ (u:=p.1.val) (v:=p.2.val)
      ⟨p.1.property.1,h.1⟩ ⟨p.2.property.1,h.2⟩

end Sheet

end Fabric

end PMix.Fixed
