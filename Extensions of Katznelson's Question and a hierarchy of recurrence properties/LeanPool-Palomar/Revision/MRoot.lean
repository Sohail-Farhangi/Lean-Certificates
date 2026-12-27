module
public import Revision.MSplit
public import Revision.MAdd

/-! The lowest prefix is isomorphic to one group rotation over the point. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



open Lifting MeasureTheory

variable {n : ℕ} {g : Motion (X n)} {d : Base}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : System Y} {μ : ProbabilityMeasure Y}

theorem Model.root (C : Model g 0 S) (h : Tri g d) (hu : ∃! η, S.InvariantLaw η)
    (he : S.ErgodicLaw μ) : Height 1 (measured he.1) := by
  let K := Multiplicative Base
  let _ : MetricSpace K := metrizableSpaceMetric K
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let f : Y → Unit × K := fun y => ((),Multiplicative.ofAdd (C.r y).1)
  have hf : Continuous f := continuous_const.prodMk C.sec.fst
  have hi : Injective f := by
    intro x y e
    have ha : Agree 0 (C.r x) (C.r y) :=
      ⟨congrArg Prod.snd e,fun i hi => False.elim (by omega)⟩
    simpa only [C.right] using (C.pair _ _).mpr ha
  have hs : Surjective f := by
    rintro ⟨⟨⟩,k⟩
    exact ⟨C.p (k.toAdd,1), Prod.ext rfl (congrArg Multiplicative.ofAdd (C.splits (k.toAdd,1)).1)⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨hi,hs⟩) hf
  have h0 : Subsingleton seed.Y := inferInstanceAs (Subsingleton Unit)
  refine add_level (Z:=seed) (m:=0) h0 (ergodic_point h0) hu he e.toMeasurableEquiv
    (fun j _ => Multiplicative.ofAdd (j • d)) (fun _ => measurable_const) ?_
  exact fun j y => Prod.ext rfl (congrArg Multiplicative.ofAdd
    ((C.move j y).1.trans ((h.zpow j).1 _)))

end Katznelson.Stack
end
