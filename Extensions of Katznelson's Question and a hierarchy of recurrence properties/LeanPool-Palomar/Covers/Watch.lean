module
public import Covers.Start
public import Covers.Build
public import Revision.XUWitness

/-! The common window covers in four steps and excludes the new times. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Finset Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler ShortCover

open Dynamics Paper Revised Sections
variable {X : Set Ω} (C : Record X) (p : C(Spin,Spin)) (M : Margin)

def observe (x : X) := p (x.val 0)
theorem read (x : X) (n : ℕ) :
    observe p ((C.T.homeo 1)^[n] x) = p (x.val n) := by
  rw [← Paper.at_nat,recover]
  change p (x.val (0+(n:ℤ))) = _
  rw [zero_add]

theorem short (h : X ⊆ field p M.δ) :
    Short (C.T.homeo 1) (observe p) M.δ := by
  intro i x
  rw [read]
  exact lt_trans (Set.mem_iInter.mp (h x.property).2 (⟨i.val,by omega⟩ : Fin 6))
    (half_lt_self M.dpos)

end Katznelson.ZeroCase.Clock
end
