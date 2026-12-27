module
public import Revision.XStarFlip

/-! Exactly the supremum test in (14.1), as a neighborhood of the involution. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Star
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Hull.Motion CentralShift DualGraph Drive Lifting
open scoped Matrix.Norms.L2Operator Tower.Chain
variable {n : ℕ}

def sup (i : Fin n) (g : Motion (X n)) :=
  sSup (Set.range fun x : X n => ‖read i (g.home x) + read i x‖)

def times (i : Fin n) (g : Motion (X n)) := {t : ℕ | 0 < t ∧ sup i (g^t) < 1/2}

def ball (i : Fin n) := {x : X n | ‖read i x - 1‖ < 1/4}

theorem sup_test (i : Fin n) (g : Motion (X n)) :
    sup i g < 1/2 ↔ ∀ x, ‖read i (g.home x) + read i x‖ < 1/2 := by
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α:=X n))
    ((((read_cont i).comp g.home.continuous).add (read_cont i)).norm.continuousOn)
  have he : sup i g = ‖read i (g.home u) + read i u‖ := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨u,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hu (Set.mem_univ x)
  rw [he]
  exact ⟨fun h x => lt_of_le_of_lt (hu (Set.mem_univ x)) h,fun h => h u⟩

theorem captures (i : Fin n) (g : Motion (X n)) :
    Captures (times i g) g (J i token) := by
  let f : C(X n,Mat 2) := ⟨read i,read_cont i⟩
  have hc := ((ContinuousMap.continuous_postcomp f).comp (Motion.emb (Y:=X n)).continuous.fst)
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp (hc.tendsto (J i token))
  have he := Metric.tendstoUniformly_iff.mp hu (1/2) (by norm_num)
  refine ⟨_,he,fun t ht h => ⟨ht,(sup_test _ _).mpr (fun x => ?_)⟩⟩
  have hh := h x
  change dist (read i ((J i token).home x)) (read i ((g^t).home x)) < _ at hh
  rwa [dist_comm,dist_eq_norm,negate,sub_neg_eq_add] at hh

end Katznelson.Stack.Star
end
