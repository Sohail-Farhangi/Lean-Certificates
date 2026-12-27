module
public import Revision.XBTower

/-! Simultaneous cancellation in the tuple of all inputs and all orders up to the degree bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions

variable {I : Type} [Fintype I] {g : R}

def tests (v : I → R) (d : ℕ) (f : R) : I → Stack d :=
  fun i => stack d ((v i).comp f)

theorem tensor_act (k : ℕ) (q f : R) :
    tensorPower (Fin k) (q.comp f) =
      act (fun _ => 0) f (tensorPower (Fin k) q) := by
  simp [tensorPower,act_def,multiplier,purePoly,plug_atX]

theorem all_kill (hg : 0 < g.natDegree) (hs : IsCoprime g (Polynomial.derivative g))
    (v : I → R) (hv : ∀ i, g ∣ v i) (d : ℕ) :
    ∃ u : Mix g, u.run (tests v d) = 0 := by
  classical
  obtain ⟨u,hu⟩ := simultaneous hg hs (univ.image
    (fun t : I × Fin d => (v t.1,t.2.val+1)))
  refine ⟨u,?_⟩
  funext i k
  have hh := hu _ (Finset.mem_image_of_mem _ (mem_univ (i,k))) (hv i) (Nat.succ_pos _)
  let A : (I → Stack d) →ₗ[ℚ] M (Fin (k.val+1)) :=
    { toFun := fun z => z i k
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  change A (u.run (tests v d)) = 0
  rw [Mix.map]
  change u.run (fun f => tensorPower (Fin (k.val+1)) ((v i).comp f)) = 0
  simp_rw [tensor_act]
  exact hh


end Katznelson.Additive
end
