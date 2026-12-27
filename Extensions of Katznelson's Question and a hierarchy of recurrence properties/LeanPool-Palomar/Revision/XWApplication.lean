module
public import Revision.YBLocal
public import Revision.XWControl

/-! The actual S of Theorem C achieves arbitrarily late returns in every distal test with local polynomial orbit control. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

open Degree _root_.Katznelson.Lifting.Averaging.Positive
open Drive Hull
variable {X : Set ZeroCase.Ω} {F : List Poly} {Y : Type}
  [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
  {T : System Y} {U : Set Y}

theorem along_chart (C : ZeroCase.Record X) (h : JointRoot F)
    (ht : T.Minimal) (hd : Distal T) (hu : IsOpen U) {x : Y} (hx : x ∈ U)
    (hc : Controls {k | T k x ∈ U}) (L : ℕ) :
    ∃ t ∈ C.S, L < t ∧ ∃ y ∈ U, ∀ p ∈ F, T (p.eval (t:ℤ)) y ∈ U := by
  obtain ⟨n,hn⟩ := on_controls h hc
  exact localize C ht hd hu (b:=n) hx hn L


end Katznelson.Lifting.Averaging.Phase
end
