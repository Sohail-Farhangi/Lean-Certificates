module
public import Revision.XQPrepare
public import Revision.XQGate

/-! Undo the second displacement and add the two times. Both the targets and the auxiliary returns survive. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W A : Set X}
    {F P : Finset Pol} {k : ℤ} {b : Pol} {x : X}

variable {l : ℤ}
theorem finish (h : Proper F) (k : ℤ)
    (hw : Win T (chop (insert 0 F) {k} (bend b k))
      (chop (insert 0 P) {k} (bend b k)) (gate T F k b V (patch T F k V))
      (band T P {(0,k)} W) (l-k)) :
    Win T F P V W l := by
  obtain ⟨n,hn,y,⟨hy,hz⟩,hu,hv⟩ := hw
  let z := T (-((bend b k).eval n)) y
  have ht (p : Pol) (hp : p ∈ insert 0 F) :
      T ((bend p k).eval n) z ∈ gate T F k b V (patch T F k V) (bend p k - bend b k) :=
    release_chop hy hu hp (Finset.mem_singleton_self k)
  have he (p : Pol) (hp : p ∈ insert 0 P) :
      T ((bend p k).eval n) z ∈ band T P {(0,k)} W :=
    release_chop (V:=fun _ => band T P {(0,k)} W) hz hv hp (Finset.mem_singleton_self k)
  have hw0 := ht 0 (by simp)
  have hw1 := he 0 (by simp)
  rw [gate_origin h,bend_eval,eval_zero,eval_zero,sub_self,T.zero] at hw0
  rw [bend_eval,eval_zero,eval_zero,sub_self,T.zero] at hw1
  refine ⟨k+n,by omega,z,⟨hw0.1,hw1.1⟩,?_,?_⟩
  · intro p hp
    have hh := ht p (Finset.mem_insert_of_mem hp)
    rw [← times_bend]
    rcases le_or_gt p.natDegree 1 with hl|hl
    · rwa [gate_linear h hp hl] at hh
    rw [gate_high hl] at hh
    exact hh.2 p (upper.mpr ⟨hp,hl⟩)
  intro q hq
  rw [← times_bend]
  exact (he q (Finset.mem_insert_of_mem hq)).2 (0,k) (by simp) _ hq


end Katznelson.Progression
end
