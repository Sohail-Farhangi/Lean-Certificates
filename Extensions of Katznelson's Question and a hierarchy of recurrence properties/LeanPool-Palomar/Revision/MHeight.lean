module
public import Revision.MNext
public import Revision.MRoot

/-! The explicit prefix tower has the same measurable height bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



open Lifting MeasureTheory
variable {n k : ℕ} {g : Motion (X n)} {d : Base}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {S : System Y} {μ : ProbabilityMeasure Y}

theorem Model.height (C : Model g k S) (h : Tri g d) (hk : k ≤ n)
    (hu : ∃! η, S.InvariantLaw η) (he : S.ErgodicLaw μ) :
    Height (k+1) (measured he.1) := by
  induction k generalizing Y with
  | zero => exact C.root h hu he
  | succ k ih =>
    obtain ⟨hπ,hs,ht,_⟩ := C.step h hk
    let p : Katznelson.Factor S (lower h k) := ⟨_,hπ,hs,ht⟩
    have hz := p.ergodic he
    exact C.next h hk hu he hz
      (ih (zoom h k) (by omega) (factor_unique p hu) hz)

theorem triangular_height (h : Tri g d) (hu : ∃! η, (Run g).InvariantLaw η)
    {ν : ProbabilityMeasure (X n)} (he : (Run g).ErgodicLaw ν) :
    Height (n+1) (measured he.1) := by
  refine Model.height ?_ h le_rfl hu he
  refine ⟨id,id,continuous_id,continuous_id,fun x y => ?_,fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨fun e => ⟨congrArg Prod.fst e,fun i _ => congrArg (fun z : X n => z.2 i) e⟩,
    fun h => Prod.ext h.1 (funext fun i => h.2 i i.isLt)⟩

end Katznelson.Stack
end
