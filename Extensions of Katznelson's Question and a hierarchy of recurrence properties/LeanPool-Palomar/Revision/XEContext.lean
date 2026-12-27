module
public import Revision.XEAccess
public import Revision.XETails

/-! The continuation quotient for a finite set of linear forms annihilates sufficiently deep topological commutators. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type} [Fintype I] (u : I → ℤ)

theorem long (hu : ∀ i, u i ≠ 0) {p : E T} (hp : Deep (Fintype.card I) p)
    (x : X) : tail (lines T u) x ⊆ tail (lines T u) (p.val x) := by
  obtain ⟨q,hq,he,rfl⟩ := (in_roots u Finset.univ).mp
    (access u hu Finset.univ (p:=p) (by simpa using hp))
  intro z hz
  have he' : q.2 = 1 := funext fun i => he i (Finset.mem_univ i)
  have ht : (fun i => (q.2 i).val (z i)) ∈ tail (lines T u) (q.1.val x) := hq (x,z) hz
  rw [he'] at ht
  exact ht

theorem inv_depth {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {p : G} (h : Deep n p) :
    Deep n p⁻¹ := by
  cases n with
  | zero => trivial
  | succ n => exact fun H hc hh => H.inv_mem (h H hc hh)

theorem kills (hm : T.Minimal) (hu : ∀ i, u i ≠ 0) {p : E T} (hp : Deep (Fintype.card I) p)
    (x : X) : (context u hm).r x (p.val x) := by
  apply Set.Subset.antisymm (long u hu hp x)
  have hv := long u hu (inv_depth hp) (p.val x)
  change _ ⊆ tail _ ((p⁻¹*p).val x) at hv
  rw [inv_mul_cancel] at hv
  exact hv


end Katznelson.Progression
end
