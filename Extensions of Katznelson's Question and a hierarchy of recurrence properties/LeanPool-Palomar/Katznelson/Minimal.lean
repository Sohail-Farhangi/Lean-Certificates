module
public import Katznelson.Dynamics
public import Mathlib.Topology.Metrizable.Basic

@[expose] public section
noncomputable section
namespace Katznelson.System
open Set
variable {X : Type} [TopologicalSpace X] {T : System X}

theorem Minimal.full (hm : T.Minimal) {A : Set X} (ha : A.Nonempty)
    (hc : IsClosed A) (hi : T.Invariant A) : A = univ := by
  apply eq_univ_of_forall
  obtain ⟨x,hx⟩ := ha
  intro y
  by_contra hy
  obtain ⟨i,h⟩ := hm x _ hc.isOpen_compl ⟨y,hy⟩
  exact h (hi i hx)

theorem of_no_proper {A : Set X} (hc : IsClosed A) (hi : T.Invariant A)
    (hm : ∀ B ⊆ A, B.Nonempty → IsClosed B → T.Invariant B → A ⊆ B) :
    (T.Restricted A hi).Minimal := by
  intro x U ho hn
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨y,hy⟩ := hn
  by_contra! hx
  let B := A ∩ ⋂ i, T i ⁻¹' Vᶜ
  have hB : IsClosed B := hc.inter (isClosed_iInter fun i =>
    hV.isClosed_compl.preimage (T.cont i))
  have hI : T.Invariant B := by
    intro i z hz
    refine ⟨hi i hz.1,mem_iInter.mpr fun j => ?_⟩
    change T j (T i z) ∉ V
    rw [← T.add]
    exact mem_iInter.mp hz.2 (j+i)
  have hN : B.Nonempty := ⟨x.val,x.property,mem_iInter.mpr hx⟩
  have hyB := hm B inter_subset_left hN hB hI y.property
  have hz : T 0 y ∉ V := mem_iInter.mp hyB.2 0
  rw [T.zero] at hz
  exact hz hy

theorem min_inside [CompactSpace X] {A : Set X}
    (ha : A.Nonempty) (hc : IsClosed A) (hi : T.Invariant A) :
    ∃ B ⊆ A, B.Nonempty ∧ IsClosed B ∧ ∃ h : T.Invariant B, (T.Restricted B h).Minimal := by
  let S := {B : Set X | B.Nonempty ∧ IsClosed B ∧ T.Invariant B}
  have hlim : ∀ c ⊆ S, IsChain (fun a b => a ⊆ b) c → c.Nonempty →
      ∃ b ∈ S, ∀ s ∈ c, b ⊆ s := by
    intro c hs hd hn
    have : Nonempty c := hn.to_subtype
    refine ⟨⋂₀ c,⟨?_,isClosed_sInter (fun _ hb => (hs hb).2.1),?_⟩,
      fun _ hb => sInter_subset_of_mem hb⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (show IsChain (fun a b => a ⊇ b) c from hd.symm).directedOn (fun _ hb => (hs hb).1)
        (fun _ hb => (hs hb).2.1.isCompact) (fun _ hb => (hs hb).2.1)
    · intro i x hx
      exact mem_sInter.mpr fun b hb => (hs hb).2.2 i (mem_sInter.mp hx b hb)
  obtain ⟨B,hsub,⟨hn,hc',hi'⟩,hm⟩ := zorn_superset_nonempty S hlim A ⟨ha,hc,hi⟩
  exact ⟨B,hsub,hn,hc',hi',of_no_proper hc' hi'
    (fun _ hs hn' hcl hI => hm ⟨hn',hcl,hI⟩ hs)⟩

/-- Shift convention: reading position i after time n reads i+n. -/
def shift (D : Type) [TopologicalSpace D] : System (ℤ → D) where
  run n f i := f (i+n)
  zero f := funext fun i => by simp
  add i j f := funext fun k => by simp [add_assoc]
  cont _ := continuous_pi fun _ => continuous_apply _

end Katznelson.System
end
