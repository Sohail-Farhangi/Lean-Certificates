module

public import PMix.SectorMotion

/-! # A localized three-cycle yields a patch -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Triad
open PMix.Sectors
open scoped Classical
variable {X Γ : Type*} {g : Γ → X → X} {U V W : Set X} {a b c x y z : X}
  {e f : Equiv.Perm X} {n : ℕ}


theorem three_patch (hm : Moves g) (he : Acts g e)
    (ha : e a = b) (hb : e b = c) (hc : e c = a)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x, x ∉ ({a,b,c} : Set X) → e x = x) :
    ({a,b,c} : Set X) ∈ patches g 3 := by
  have hi : Spin g ({a,b,c} : Set X) e := by
    refine ⟨?_,e.injective.injOn,h,fun _ _ ↦ ⟨_,he,rfl,rfl⟩⟩
    rintro _ (rfl|rfl|hx)
    · simp [ha]
    · simp [hb]
    rw [mem_singleton_iff] at hx
    simp [hx,hc]
  refine ⟨hi.localize hm ?_,by simp,?_⟩
  · rintro S hs ⟨z,hz⟩ hf
    have hp := hf hz
    have hp' := hf hp
    rcases hs hz with (rfl|rfl|hd)
    · rw [ha,hb] at hp'
      rw [ha] at hp
      simp [insert_subset_iff,hz,hp,hp']
    · rw [hb,hc] at hp'
      rw [hb] at hp
      simp [insert_subset_iff,hz,hp,hp']
    rw [mem_singleton_iff] at hd
    rw [hd,hc,ha] at hp'
    rw [hd,hc] at hp
    rw [hd] at hz
    simp [insert_subset_iff,hz,hp,hp']
  rw [ncard_insert_of_notMem (by simp [hab,hac]) (by simp),
    ncard_insert_of_notMem (by simp [hbc]) (by simp),ncard_singleton]

end Triad

end PMix.Fixed
