module
public import Revision.DGCombine
public import Katznelson.Smooth

/-! A continuous outcome on the product of spheres, by the zero-move estimate. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


namespace Plan.Family
variable {m n : ℕ} {κ : ℝ} {O : Head m κ} {I : Plan O n} (F : I.Family)

variable [NeZero n]

theorem smooth (hk : κ < 1) :
    ∃ f : F.Space → Spin, Continuous f ∧ ∀ x y a, F.edge x y a →
      dist (f y) (twist m (mult a) * f x) ≤ 5*κ := by
  let η := min O.δ (Finset.univ.inf' Finset.univ_nonempty (fun i => (F.A i).δ))
  have hp : 0 < η :=
    lt_min O.pos ((lt_inf'_iff _).mpr (fun i _ => (F.A i).pos))
  have he (x y : F.Space) (h : dist x y ≤ η/2) : F.edge x y none := by
    have hu := (dist_comm y x).trans_le h |>.trans_lt (half_lt_self hp)
    have hv := (Prod.dist_eq ..).symm.trans_lt hu
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hv
    constructor
    · intro i
      simpa [lead] using ((dist_le_pi_dist _ _ i).trans_lt h₁).trans_le
        (min_le_left O.δ (Finset.univ.inf' Finset.univ_nonempty (fun i => (F.A i).δ)))
    intro i
    have hi : dist (y.2 i) (x.2 i) < (F.A i).δ :=
      ((dist_le_pi_dist _ _ i).trans_lt h₂).trans_le
        ((min_le_right _ _).trans (inf'_le (fun j => (F.A j).δ) (mem_univ i)))
    rw [Prod.dist_eq] at hi
    obtain ⟨hp,hq⟩ := max_lt_iff.mp hi
    refine ⟨.inl rfl,.inl rfl,⟨∅,by simp,fun j _ => ?_⟩,∅,by simp,fun j _ => ?_⟩
    · simpa [lead] using (dist_le_pi_dist _ _ j).trans_lt hp
    · simpa [mult] using (dist_le_pi_dist _ _ j).trans_lt hq
  obtain ⟨f,hf,h⟩ := smooth_cover id surjective_id F.paint hk (half_pos hp)
    (fun x y h => by simpa [mult,dist_comm] using (he x y h).ok)
  refine ⟨f,hf,fun x y a hxy => ?_⟩
  apply (dist_triangle _ (F.paint y) _).trans
  apply (add_le_add (h y) (dist_triangle _ (twist m (mult a) * F.paint x) _)).trans
  rw [spin_left,dist_comm (F.paint x)]
  have hx : dist (f x) (F.paint x) ≤ 2*κ := h x
  linarith [hxy.ok]

end Plan.Family

end Katznelson.DualGraph
end
