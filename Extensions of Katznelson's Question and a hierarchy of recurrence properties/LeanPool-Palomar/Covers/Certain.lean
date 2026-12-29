module
public import Covers.Events

/-! Purity on the one-bit cylinders suffices, also for profiles on the boundary of the closed set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Belief
open Set Filter Topology Function TopologicalSpace Routing

namespace Law
variable {S : Set Profile}

theorem keep {μ : Law S} {D : Event} (h : μ.mass D = 1) (C : Event) :
    μ.mass (C ⊓ D) = μ.mass C := by
  linarith [μ.sum D, μ.le_right C Dᶜ, (μ.bound (C ⊓ Dᶜ)).1,μ.split C D]

theorem inside {μ : Law S} {p : Profile} (hs : IsClosed S)
    (h : ∀ i, μ.mass (bit i (p i)) = 1) {C : Event} (hc : 0 < μ.mass C) :
    p ∈ S ∧ p ∈ C := by
  classical
  have hi (F : Finset ℕ) (D : Event) (hd : 0 < μ.mass D) :
      ∃ q ∈ S, q ∈ D ∧ ∀ i ∈ F, q i = p i := by
    induction F using Finset.induction_on generalizing D with
    | empty =>
      by_contra! hn
      exact ne_of_gt hd (μ.property.2.2.1 D
        (disjoint_left.mpr (fun _ hD hS => by simpa using hn _ hS hD)))
    | @insert i F _ ih =>
      obtain ⟨q,hq,⟨hD,hb⟩,hx⟩ := ih (D ⊓ bit i (p i)) (by rw [keep (h i)]; exact hd)
      exact ⟨q,hq,hD,fun j hj => (Finset.mem_insert.mp hj).elim
        (fun e => e.symm ▸ (show q i = p i from hb)) (hx j)⟩
  obtain ⟨q,⟨hq,hq'⟩,hh⟩ := (hs.isCompact.inter_right C.isClopen.1).inter_iInter_nonempty
    (fun i => (bit i (p i):Set Profile)) (fun i => (bit _ _).isClopen.1) (by
      intro F
      obtain ⟨q,hq,hd,hf⟩ := hi F C hc
      exact ⟨q,⟨hq,hd⟩,mem_iInter₂.mpr hf⟩)
  have he : q = p := funext fun i => mem_iInter.mp hh i
  exact he ▸ And.intro hq hq'

theorem pure {μ : Law S} (hs : IsClosed S)
    (h : ∀ i, μ.mass (bit i true) * (1-μ.mass (bit i true)) = 0) :
    ∃ p : S, μ = point p := by
  have hh (i : ℕ) : ∃ b, μ.mass (bit i b) = 1 := by
    rcases mul_eq_zero.mp (h i) with he|he
    · have ht := μ.sum (bit i true)
      rw [bit_flip,he,zero_add] at ht
      exact ⟨false,ht⟩
    exact ⟨true,by linarith⟩
  choose p hp using hh
  have hm := (inside hs hp (C:=⊤) (by rw [μ.mass_top]; norm_num)).1
  refine ⟨⟨p,hm⟩,Subtype.ext (funext fun C => ?_)⟩
  change μ.mass C = hit p C
  by_cases he : p ∈ C
  · rw [hit_yes he]
    have hd : μ.mass Cᶜ ≤ 0 := not_lt.mp fun h' => (inside hs hp h').2 he
    linarith [μ.sum C, (μ.bound C).2]
  rw [hit_no he]
  exact le_antisymm (not_lt.mp fun h' => he (inside hs hp h').2) (μ.bound C).1

end Law

end Katznelson.Belief
end
