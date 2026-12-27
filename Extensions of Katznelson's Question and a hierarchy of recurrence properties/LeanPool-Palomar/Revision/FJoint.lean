module
public import Revision.FData

/-! The relative metric makes evaluation jointly continuous on the restricted frame space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Frames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Drive
variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {T : System X} {S : System Y}

namespace Data
variable (a : Data T S) [T2Space Y]

theorem joint [CompactSpace X] : Continuous fun p : a.Space × a.Fiber => p.1.val p.2 := by
  let A := {z : (a.Space × a.Fiber) × X | z.1.1.val z.1.2 = z.2}
  apply continuous_of_isClosed_graph
  change IsClosed A
  have rel : closure A ⊆ {z | a.base z.1.1 = a.π z.2} := by
    apply closure_minimal _ (isClosed_eq
      (a.base_cont.comp (continuous_fst.comp continuous_fst)) (a.hp.comp continuous_snd))
    intro z hz
    exact (a.above _ z.1.2).symm.trans (congrArg a.π hz)
  apply isClosed_of_closure_subset
  intro z hz
  have eq : a.π (z.1.1.val z.1.2) = a.π z.2 :=
    (a.above _ _).trans (rel hz)
  let x := z.1.2
  let F := fun u : (a.Space × a.Fiber) × X =>
    (a.d (u.1.1.val x) u.2, a.d x u.1.2)
  have hc : ContinuousOn F (closure A) := by
    apply ContinuousOn.prodMk
    · exact a.hd.cont.comp (((a.eval_cont x).comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd).continuousOn (fun u hu => (a.above _ x).trans (rel hu))
    · exact a.hd.cont.comp (continuous_const.prodMk (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst))).continuousOn
        (fun u _ => x.property.trans u.1.2.property.symm)
  have hf : MapsTo F A (Set.diagonal ℝ) := by
    intro u hu
    change a.d (u.1.1.val x) u.2 = a.d x u.1.2
    rw [← (show u.1.1.val u.1.2 = u.2 from hu),a.keeps]
  have he := hf.closure_of_continuousOn hc hz
  rw [isClosed_diagonal.closure_eq] at he
  change a.d (z.1.1.val x) z.2 = a.d x x at he
  rw [a.hd.self] at he
  exact of_not_not fun h => (a.hd.pos _ _ eq h).ne' he

theorem met [CompactSpace X] : MetrizableSpace a.Space := by
  let f : C(a.Space × a.Fiber,X) := ⟨_,a.joint⟩
  have hinj : Injective f.curry := by
    intro u v h
    exact Subtype.ext (funext fun x => congrArg (fun g : C(a.Fiber,X) => g x) h)
  exact (f.curry.continuous.isClosedEmbedding hinj).isEmbedding.metrizableSpace

end Data

end Katznelson.Lifting.Frames
end
