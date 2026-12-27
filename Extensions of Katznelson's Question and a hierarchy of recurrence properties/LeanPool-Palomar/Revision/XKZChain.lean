module
public import Revision.XKZAdvance

/-! An increasing chain of obstructions and its set of positive distances. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

variable {ε : ℝ}
open Classical in
theorem chain (he : 0 < ε) :
    ∃ A : ℕ → Stage ε, Monotone (fun k => (A k).D) ∧
      ∀ k, Ruins (A (k+1)).D (k+2) := by
  choose f hf using fun k (B : Stage ε) => advance B (k+2) (by omega)
  let A : ℕ → Stage ε := Nat.rec (start he) f
  refine ⟨A, monotone_nat_of_le_succ (fun k => (hf k (A k)).1),fun k => (hf k (A k)).2⟩

def distSet (A : ℕ → Stage ε) : Set ℕ :=
  {n | 0 < n ∧ ∃ k, (n:ℤ) ∈ (A k).D ∨ -(n:ℤ) ∈ (A k).D}

theorem no_zero (he : ε < 1) (A : Stage ε) : (0:ℤ) ∉ A.D := by
  obtain ⟨F,f,hg,hc,_,h⟩ := A.works {0}
  have hh : F.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hc
    simp at hc
    linarith [A.lt]
  obtain ⟨x,hx⟩ := hh
  intro h0
  have hv := h x hx 0 h0
  rw [add_zero] at hv
  exact (show ∀ a : ZMod 2, a ≠ a+1 by decide) _ hv

theorem recurrent (he : ε < 1) {A : ℕ → Stage ε}
    (hr : ∀ k, Ruins (A (k+1)).D (k+2)) : ChromaticRec (distSet A) := by
  rintro k ⟨c,hc⟩
  let e := Fin.castLEEmb (show k ≤ k+2 by omega)
  obtain ⟨x,y,h,hxy⟩ := hr k (fun a => e (c a))
  have eq : c x = c y := e.injective hxy
  have hne : y ≠ x := fun hx => no_zero he (A (k+1)) (by rwa [hx,sub_self] at h)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · let n := (x-y).toNat
    have hn : n ∈ distSet A := ⟨by dsimp [n]; omega,k+1,Or.inr (by rwa [show y-x = -(n:ℤ) by dsimp [n]; omega] at h)⟩
    exact hc _ hn hn.1 y (by rwa [show y+(n:ℤ) = x by dsimp [n]; omega])
  · let n := (y-x).toNat
    have hn : n ∈ distSet A := ⟨by dsimp [n]; omega,k+1,Or.inl (by rwa [show y-x = (n:ℤ) by dsimp [n]; omega] at h)⟩
    exact hc _ hn hn.1 x (by rw [show x+(n:ℤ) = y by dsimp [n]; omega,eq])

end Katznelson.Correspondence.Kriz
end
