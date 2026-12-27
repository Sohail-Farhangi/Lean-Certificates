module
public import Revision.DGAxes
public import Revision.DGShape

/-! The two networks on equal finite products; the second group leaves its clock slots idle. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin
open CentralShift
open scoped Matrix.Norms.L2Operator


namespace Wheel
open Classical
variable {m q : ℕ} {κ : ℝ} {O : Head m κ}
    (W : Wheel q O.S.P O.δ) {I : Plan O W.clock.r}
    (A : Axes I q (Fintype.card (W.clock.V → Fin q)))

abbrev Slots := Fin W.clock.r ⊕ (Σ i, Fin (A.F.A i).M)

def L : Shape where
  ι := W.Slots A
  fin := inferInstance
  width := Sum.elim (fun _ => W.k) (fun i => (A.G i.1).k)

def leftNet : Network q where
  V := W.clock.V × A.V
  fin := inferInstance
  E := A.One W.clock.E W.clock.last
  high := A.high₁ W.clock.E W.clock.last W.clock.high rfl
  strict := fun _ _ h e => (W.clock.up _ _ h.1).ne (congrArg (fun z => W.clock.last z.1) e)
  L := W.L A
  tag := fun x => Sum.elim (W.clock.tick x.1) (fun i => (A.G i.1).t (x.2 i.1) i.2)

def rightNet : Network q where
  V := A.V
  fin := inferInstance
  E := A.Both
  high := A.high₂
  strict := fun _ _ h e => (A.G ⟨0,W.pos⟩).strict _ _ (h _) (congrFun e _)
  L := W.L A
  tag := fun x => Sum.elim (fun _ => 0) (fun i => (A.G i.1).t (x i.1) i.2)

def see (z : (W.L A).G × (W.L A).G) : A.F.Space :=
  (fun i => W.w (z.1 (.inl i)),fun i =>
    (fun l => (A.G i).w (z.1 (.inr ⟨i,l⟩)),fun l => (A.G i).w (z.2 (.inr ⟨i,l⟩))))

theorem see_cont : Continuous (W.see A) := by
  have c₁ (i : (W.L A).ι) : Continuous (fun z : (W.L A).G × (W.L A).G => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have c₂ (i : (W.L A).ι) : Continuous (fun z : (W.L A).G × (W.L A).G => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact (continuous_pi fun i => W.cont.comp (c₁ (.inl i))).prodMk
    (continuous_pi fun i =>
      (continuous_pi fun l => (A.G i).cont.comp (c₁ (.inr ⟨i,l⟩))).prodMk
      (continuous_pi fun l => (A.G i).cont.comp (c₂ (.inr ⟨i,l⟩))))
end Wheel

end Katznelson.DualGraph
end
