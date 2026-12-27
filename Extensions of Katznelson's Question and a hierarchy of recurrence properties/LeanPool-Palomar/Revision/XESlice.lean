module
public import Revision.XEOpen

/-! In a closed invariant family of tuples, having identical sets of continuations is a closed equivalence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type}
def tail (C : Set (X × (I → X))) (x : X) := {z | (x,z) ∈ C}

theorem closed_order (hm : T.Minimal) {C : Set (X × (I → X))}
    (hc : IsClosed C) (he : ∀ p : E T, ∀ x z, (x,z) ∈ C → (p.val x,p.val ∘ z) ∈ C) :
    IsClosed {w : X × X | tail C w.1 ⊆ tail C w.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x,y⟩ hh
  obtain ⟨z,hz,hy⟩ := Set.not_subset.mp hh
  have hp : Continuous (fun a : E T × X => (a.2,a.1.val ∘ z)) :=
    continuous_snd.prodMk (continuous_pi fun i => (ellis_eval T (z i)).comp continuous_fst)
  let V := (fun a : E T × X => (a.2,a.1.val ∘ z)) ⁻¹' Cᶜ
  have ho : IsOpen V := hc.isOpen_compl.preimage hp
  have hm' : IsOpenMap (Prod.map (fun p : E T => p.val x) (id : X → X)) :=
    (open_eval hm x).prodMap (fun U hu => by simpa using hu)
  apply Filter.mem_of_superset ((hm' V ho).mem_nhds (show (x,y) ∈ _ from
    ⟨(1,y),hy,rfl⟩))
  rintro _ ⟨⟨p,b⟩,hb,rfl⟩ h
  exact hb (h (he p x z hz))

theorem closed_same (hm : T.Minimal) {C : Set (X × (I → X))}
    (hc : IsClosed C) (he : ∀ p : E T, ∀ x z, (x,z) ∈ C → (p.val x,p.val ∘ z) ∈ C) :
    IsClosed {w : X × X | tail C w.1 = tail C w.2} := by
  have h := closed_order hm hc he
  simpa only [Set.inter_def,Set.mem_ofPred_eq,Set.mem_preimage,Prod.fst_swap,Prod.snd_swap,
    Set.Subset.antisymm_iff.symm] using h.inter (h.preimage continuous_swap)


end Katznelson.Progression
end
