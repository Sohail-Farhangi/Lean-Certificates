module
public import Revision.XEOpen

/-! Forward invariance under a tuple of Ellis maps implies invariance under its inverse by compact right-topological algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]

theorem inverse_mem (hr : ∀ a : G, Continuous fun g => g*a) (H : Set G)
    (hc : IsClosed H) (hm : ∀ p ∈ H, ∀ q ∈ H, p*q ∈ H) (p : G) (hp : p ∈ H) :
    p⁻¹ ∈ H := by
  let J := (fun x => x*p) '' H
  have hj : ∀ a ∈ J, ∀ b ∈ J, a*b ∈ J := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨a*p*b,hm _ (hm a ha p hp) b hb,mul_assoc ..⟩
  obtain ⟨e,⟨q,hq,rfl⟩,he⟩ := exists_idempotent_in_compact_subsemigroup hr J
    ⟨p*p,p,hp,rfl⟩ (hc.isCompact.image (hr p)) hj
  have h : q*p = 1 := mul_left_cancel (a:=q*p) (by rwa [mul_one])
  exact (eq_inv_of_mul_eq_one_left h) ▸ hq

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

omit [CompactSpace X] [Fact (Distal T)] in
theorem central (p : E T) (n : ℤ) : Commute p (Hull.step T n) := by
  refine closure_minimal (s:=Set.range (Hull.step T)) (t:={q | Commute q (Hull.step T n)}) ?_
    (isClosed_eq (Hull.right T _) (Hull.left T _)) (dense_step T p)
  rintro _ ⟨m,rfl⟩
  change Hull.step T m * _ = Hull.step T n * _
  rw [← step_add,← step_add,add_comm]


end Katznelson.Progression
end
