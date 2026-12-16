module
public import Katznelson.Wall

/-! Erase vertices one slot at a time. Only the old seam and two adjacent slots can be new defects. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p : ℕ} [NeZero p]

def reset (a b : ℕ) (x : Wall m p) : Wall m p := fun i t =>
  if i.val < a ∨ i.val = a ∧ t.val < b then 0 else x i t

omit [NeZero p] in
theorem reset_start : reset 0 0 = (id : Wall m p → Wall m p) := by
  funext x i t
  simp [reset]

omit [NeZero p] in
theorem reset_end : reset m 0 = (fun _ : Wall m p => (0 : Wall m p)) := by
  funext x i t
  simp [reset,i.isLt]

theorem reset_next (a : ℕ) : reset a p = (reset (a+1) 0 : Wall m p → Wall m p) := by
  funext x i t
  simp only [reset]
  split_ifs <;> first | rfl | have := t.val_lt; omega

def seam (i : Fin m) (t : ZMod p) : Finset (Fin m × ZMod p) :=
  {(i,t),(i,t-1),(i,-1)}

omit [NeZero p] in
theorem seam_le (i : Fin m) (t : ZMod p) : (seam i t).card ≤ 3 := by
  unfold seam
  exact le_trans (card_insert_le _ _) (Nat.succ_le_succ
    ((card_insert_le _ _).trans (by simp)))

theorem reset_preserve (i : Fin m) (t : ZMod p) (j : Fin m) (s : ZMod p)
    (he : (j,s) ∉ seam i t)
    (x y : Wall m p) (h : x j s = y j (s+1)) (a b : ℕ)
    (ha : a = t.val ∨ a = t.val+1) (hb : b = t.val ∨ b = t.val+1) :
    reset i.val a x j s = reset i.val b y j (s+1) := by
  unfold reset
  rw [h]
  by_cases hj : j.val = i.val
  · have ji := Fin.ext hj
    subst j
    have e₁ : s.val ≠ t.val := fun e => he (by simp [seam,ZMod.val_injective p e])
    have e₂ : (s+1).val ≠ t.val := fun e =>
      he (by have w : s = t-1 := eq_sub_of_add_eq (ZMod.val_injective p e); simp [seam,w])
    have e₃ : (s+1).val ≠ 0 := fun e =>
      he (by have w : s = -1 := eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).mp e)
             simp [seam,w])
    have hv : (s+1).val = (s.val+1)%p := by
      rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    have hs := s.val_lt
    have u : s.val+1 < p := by
      by_contra! huv
      rw [show s.val+1=p by omega,Nat.mod_self] at hv
      contradiction
    rw [Nat.mod_eq_of_lt u] at hv
    split_ifs <;> first | rfl | omega
  split_ifs <;> first | rfl | omega


theorem fits_step (i : Fin m) (t : ZMod p) {k : ℕ} {l : List (Wall m p)}
    (bl : fits k l) (u : List (Wall m p))
    (hu : ∀ y ∈ u, ∃ x ∈ l, reset i.val t.val x = y ∨ reset i.val (t.val+1) x = y) :
    fits (k+1) u := by
  have H (y) (h : y ∈ u) : ∃ x ∈ l, ∃ a, (a = t.val ∨ a = t.val+1) ∧ reset i.val a x = y := by
    obtain ⟨x,hx,e|e⟩ := hu _ h
    · exact ⟨x,hx,_,Or.inl rfl,e⟩
    · exact ⟨x,hx,_,Or.inr rfl,e⟩
  have hs : faults u ⊆ faults l ∪ seam i t := by
    rintro ⟨j,s⟩ hj
    apply mem_union.mpr
    by_cases he : (j,s) ∈ seam i t
    · exact Or.inr he
    obtain ⟨x,hx,y,hy,hne⟩ := fault_iff.mp hj
    obtain ⟨v,hv,a,ha,rfl⟩ := H x hx
    obtain ⟨w,hw,b,hb,rfl⟩ := H y hy
    exact Or.inl (fault_iff.mpr ⟨v,hv,w,hw,fun e =>
      hne (reset_preserve i t j s he v w e a b ha hb)⟩)
  unfold fits
  rw [Nat.mul_succ]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add bl (seam_le i t)))

theorem wall_contract (k : ℕ) :
    Contracts (@fits m p _) k id := by
  suffices ∀ a ≤ m, Contracts (@fits m p _) k (reset a 0) by
    simpa only [reset_start] using this 0 (Nat.zero_le _)
  intro a ha
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [reset_end]
    exact .done _ (fits_zero _)
  | of_succ a ha ih =>
    suffices ∀ b ≤ p, Contracts (@fits m p _) k (reset a b) from this 0 (Nat.zero_le _)
    intro b hb
    induction hb using Nat.decreasingInduction with
    | self => rwa [reset_next]
    | of_succ b hb ind =>
      refine .step ?_ ind
      intro l bl
      have h := fits_step ⟨a,ha⟩ (b : ZMod p) bl
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hb] at h
      exact h

theorem wall_filter : Filtration (rotors m p) fits where
  inc := fun e h => le_trans h (Nat.mul_le_mul_left 3 e)
  face := fits_face
  inv := fits_sh
  contract := wall_contract
  base := ⟨0,fits_zero _ _ (by simp)⟩

end Katznelson.Hamming
end
