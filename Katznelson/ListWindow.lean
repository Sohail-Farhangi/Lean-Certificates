module
public import Katznelson.ListPanel

/-! Simultaneous finite-window comparison, with a single permutation of the same samples at every observation time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

def interior (A : Fleet) (t : ℕ) (j : ℤ) := ∀ z ∈ window t, Inside A t (z+j)

def drawAt (s : Shift A t) (e : Extra) (j : ℤ) (x : Hand t) :=
  U.lineAt P h (U.roof.index P h s x e) j

theorem index_good (s : Shift A t) (x : Hand t) (e : Extra) :
    Valid A t (U.roof.index P h s x e) :=
  ⟨Nat.cast_nonneg _,Int.ofNat_lt.mpr (pack A t (s - U.roof.bias P h,x,e)).isLt⟩

variable (Y : Panel A t)

theorem compare (he : U.header P h = Y.header P h) :
    ∃ σ : Equiv.Perm (Hand t), ∀ (s : Shift A t) (e : Extra) (j : ℤ), interior A t j →
      Often (rate t) (fun x => Agree t (U.drawAt P h s e j x) (Y.drawAt P h s e j (σ x))) := by
  obtain ⟨σ,hσ⟩ := U.roof.couple P h Y.roof he
  refine ⟨σ,fun s e j hj => ?_⟩
  let p (z : ↥(window t)) (x : Hand t) :=
    U.roof.clip P h ((deck A).digits A (z.val+j)) (U.roof.index P h s x e) =
    Y.roof.clip P h ((deck A).digits A (z.val+j)) (Y.roof.index P h s (σ x) e)
  have ho := Lists.simultaneous p (fun z => hσ s e ((deck A).digits A (z.val+j)))
  rw [Fintype.card_coe] at ho
  refine (ho.weaken (table t).budget).mono ?_
  intro x hx z hz
  unfold drawAt
  rw [U.shifted,Y.shifted]
  apply Prod.ext
  · rw [U.printed _ _ _ _ (U.index_good P h s x e) (hj z hz),
      Y.printed _ _ _ _ (Y.index_good P h s (σ x) e) (hj z hz)]
    exact hx ⟨z,hz⟩
  exact funext fun i => (U.low_values P h _ _ i).trans (Y.low_values P h _ _ i).symm

end Panel

end Katznelson.Refresh
end
