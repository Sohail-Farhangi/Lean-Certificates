module
public import Katznelson.Divide
public import Katznelson.Assembly

/-! Read the part of the random table attached to a single layer. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable {m B D L : ℕ} {ρ : ℝ} (F : Reducer (Fin P) m ρ)
    (H : Rows n M F.s) (z : H.Seed P) {x y : H.V} {a : Move n}

def trim (k : ℕ) (d : Fin n → ℤ) (i : Fin n) : ℤ := if i.val ≤ k then d i else 0
theorem trim_bound (k : ℕ) {d : Fin n → ℤ} (hd : ∀ i, |d i| ≤ (D:ℤ))
    (i : Fin n) : |trim k d i| ≤ (D:ℤ) := by
  unfold trim
  split
  · exact hd i
  simp

def raw (k : ℕ) (x : H.V) (d : Fin n → ℤ) :=
  if hk : k < n then F.g (H.vec z ⟨k,hk⟩ x (trim k d)) else 1

theorem raw_ok (hb : 0 < B) (hL : 8 ≤ F.tol * (L:ℝ)) (hρ : 0 < ρ) (h : H.Step x y a)
    (k : ℕ) (hx : |H.level z B D L x-k| < 1) (hy : |H.level z B D L y-k| < 1)
    (d d' : Fin n → ℤ) (hd : ∀ i, |d i| ≤ (D:ℤ)) (hd' : ∀ i, |d' i| ≤ (D:ℤ))
    (he : ∀ i : Fin n, i.val ≤ k → d' i = d i + lead a i) :
    dist (raw F H z k y d') (twist m (later a k) * raw F H z k x d) ≤ ρ := by
  by_cases hk : k < n
  case neg =>
    have hz : later a k = 0 := by
      cases a with
      | none => rfl
      | some j => simp [later,show ¬ k < j.val by omega]
    simpa [raw,hk,hz] using hρ.le
  let i : Fin n := ⟨k,hk⟩
  have h₁ := H.lower (z := z) (i := i) (D := D) (L := L) (x := x) hb
    (by change _ < (k:ℝ)+1; linarith [(abs_lt.mp hx).2]) _ (trim_bound k hd)
  have h₂ := H.lower (z := z) (i := i) (D := D) (L := L) (x := y) hb
    (by change _ < (k:ℝ)+1; linarith [(abs_lt.mp hy).2]) _ (trim_bound k hd')
  rw [raw,raw,dite_eq_left hk,dite_eq_left hk]
  refine (F.ok _ _ _ (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) h₁))
    (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) h₂)) ?_).le
  intro q
  apply le_trans _ (hL.trans (mul_le_mul_of_nonneg_left h₁.le F.pos.le))
  cases a with
  | none =>
    obtain ⟨l,hl⟩ := h
    have heq : trim k d' = trim k d := by
      funext j
      by_cases hj : j.val ≤ k
      · simp [trim,hj,he j hj,lead]
      simp [trim,hj]
    rw [heq,later,ch_0,one_mul]
    exact H.touched _ _ _ _ _ _ hl q
  | some j =>
    rw [show y = x+H.push j from h]
    apply H.translated
    intro r hr
    change r.val ≤ k at hr
    simp [trim,hr,he r hr]

end Katznelson.FiniteRotation.Rows
end
