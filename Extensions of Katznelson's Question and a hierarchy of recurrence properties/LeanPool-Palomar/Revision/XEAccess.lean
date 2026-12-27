module
public import Revision.XELever
public import Revision.XEProjection
public import Revision.XEDepth

/-! A commutator of sufficient depth can be localized to the initial slot of an arithmetic progression. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type} (u : I → ℤ)

theorem access (h : ∀ i, u i ≠ 0) (D : Finset I) {p : E T} (hp : Deep D.card p) :
    p ∈ roots u D T := by
  classical
  induction D using Finset.induction_on generalizing p with
  | empty => exact (in_roots ..).mpr ⟨_,on_diagonal T u p,by simp,rfl⟩
  | @insert i D hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hp
    refine hp _ (closed_roots u _) ?_
    intro a ha b
    obtain ⟨q,hq,hqd,rfl⟩ := (in_roots u D).mp (ih ha)
    obtain ⟨r,hr,m,hm⟩ := lever_project T u i (h i) b
    have hq' : q ∈ symmetries T (lines T u) isClosed_closure := hq
    have hr' : r ∈ symmetries T (lines T u) isClosed_closure := hr.1
    apply (in_roots ..).mpr
    refine ⟨bracket q r,mul_mem (mul_mem (mul_mem hq' hr') (inv_mem hq')) (inv_mem hr'),?_,?_⟩
    · intro j hj
      change q.2 j * r.2 j * (q.2 j)⁻¹ * (r.2 j)⁻¹ = 1
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp [hr.2]
      simp [hqd _ hj]
    · change bracket q.1 r.1 = _
      rw [hm,adjust q.1 b _ (central q.1 m) (central b m)]


end Katznelson.Progression
end
