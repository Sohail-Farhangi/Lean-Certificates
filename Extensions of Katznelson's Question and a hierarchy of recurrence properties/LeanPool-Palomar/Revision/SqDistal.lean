module
public import Revision.SqMove

/-! Direct distality on both coordinates and topological minimality via vertical translations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


open Rotations Drive
variable {a : Plane} (R : Run a)

theorem Run.distal : Distal R.T := by
  intro x y z hz
  have he : x.1 = y.1 := by
    have hc : Continuous fun p : Plane × Plane => p.1.1 - p.2.1 :=
      continuous_fst.fst.sub continuous_snd.fst
    have h : (z,z) ∈ {p : Plane × Plane | p.1.1 - p.2.1 = x.1-y.1} := by
      refine closure_minimal ?_ (isClosed_eq hc continuous_const) hz
      rintro _ ⟨n,rfl⟩
      simp only [Set.mem_ofPred_eq,R.fst,add_sub_add_left_eq_sub]
    exact sub_eq_zero.mp ((show z.1-z.1 = x.1-y.1 from h).symm.trans (sub_self _))
  let v := y.2 - x.2
  have hv : twist v x = y := Prod.ext he (add_sub_cancel _ _)
  have hc : Continuous fun p : Plane × Plane => twist v p.1 :=
    continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_const)
  have hf : (z,z) ∈ {p : Plane × Plane | twist v p.1 = p.2} := by
    refine closure_minimal ?_ (isClosed_eq hc continuous_snd) hz
    rintro _ ⟨n,rfl⟩
    exact (R.comm _ _ _).trans (congrArg _ hv)
  have hv' : z.2+v = z.2 := congrArg Prod.snd (show twist v z = z from hf)
  exact Prod.ext he (sub_eq_zero.mp (add_left_cancel (hv'.trans (add_zero _).symm))).symm

theorem Run.minimal (ha : Total a) (hu : ∃! μ, R.T.InvariantLaw μ) : R.T.Minimal := by
  apply minimal_of_symmetry hu
  rintro U ho ⟨⟨b,v⟩,hb⟩ x
  obtain ⟨i,hi⟩ := dense_minimal ha.first x.1 _ (ho.preimage
    (continuous_id.prodMk (continuous_const (y:=v)))) ⟨b,hb⟩
  let w := v - (R.T i x).2
  have hc : Continuous (twist w) := continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ⟨twist w ∘ R.T i,hc.comp (R.T.cont _),fun n y => ?_,?_⟩
  · exact (congrArg (twist w) (R.T.commute i n y)).trans (R.comm w n _)
  change ((R.T i x).1,(R.T i x).2 + (v - (R.T i x).2)) ∈ U
  rw [add_sub_cancel,R.fst]
  exact hi

end Katznelson.Square
end
