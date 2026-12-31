module

public import PCoeff.FabricCalibrate

/-! # A concrete chart with the prescribed widths and signed heights -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {a b i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

theorem choose_rows (m : Order.Marks p) :
    ∃ l r : Equiv.Perm (Fin k), Cyclic p.top m.a m.b l ∧ Cyclic p.bottom m.b m.a r := by
  have hv := m.axis.1
  have hl := hv.1
  have hr := hv.2.1
  have h₁ (i) := (hv.2.2 i).1
  have h₂ (i) := (hv.2.2 i).2
  rw [m.axis.2.2.1] at hl
  rw [m.axis.2.2.2] at hr
  obtain ⟨l,hl'⟩ := cyclic_exists hl (fun i ↦ by rw [List.cons_append,← m.axis.2.2.1]; exact h₁ i)
  obtain ⟨r,hr'⟩ := cyclic_exists hr (fun i ↦ by rw [List.cons_append,← m.axis.2.2.2]; exact h₂ i)
  rw [List.cons_append,← m.axis.2.2.1] at hl'
  rw [List.cons_append,← m.axis.2.2.2] at hr'
  exact ⟨l,r,hl',hr'⟩


def make {m : Order.Marks p} (h : Defect.Room m x z d g) : Sheet k :=
  ⟨p,m,x,z,d,g,h,_,_,(choose_rows m).choose_spec.choose_spec.1,
    (choose_rows m).choose_spec.choose_spec.2⟩

end Fabric

end PMix.Fixed
