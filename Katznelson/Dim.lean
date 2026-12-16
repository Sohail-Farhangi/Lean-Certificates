module
public import Katznelson.Visits

/-! The level field. Instead of a shortest-path metric, thicken
small-vector tests by eight per step and enlarge the label range
by one. This produces an integer-valued 1-Lipschitz envelope. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

open Classical
variable (H : Rows n M s) {B D L : ℕ} {z : H.Seed P} {x y : H.V} {a : Move n}

def Step (x y : H.V) (a : Move n) : Prop :=
  match a with
  | some j => y = x + H.push j
  | none => ∃ l : Fin M, ∀ r, r ≠ l → x r = y r

theorem step_letter (h : H.Step x y a) (i : Fin n) :
    ∃ l : H.Letter, y = x + H.motion l ∧ lead a i = H.change i l := by
  cases a with
  | some j => exact ⟨.inl (true,j),h,rfl⟩
  | none =>
    obtain ⟨l,hl⟩ := h
    refine ⟨.inr ⟨l,y l - x l⟩,?_,by simp [lead,change]⟩
    funext r
    by_cases hr : r = l
    · subst r; simp [motion]
    simp [motion,Pi.single_eq_of_ne hr,hl r hr]

theorem step_error (h : H.Step x y a) (i : Fin n) (d d' : Fin n → ℤ)
    (he : ∀ j, d' j = d j + lead a j) (q : Fin P) :
    ‖H.vec z i y d' q - ch (later a i.val) (root s) * H.vec z i x d q‖ ≤ 8 := by
  cases a with
  | some j =>
    rw [show y = x + H.push j from h]
    exact H.translated z _ _ _ _ _ (fun t _ => he t) q
  | none =>
    obtain ⟨l,hl⟩ := h
    have hd : d' = d := funext fun j => by simpa [lead] using he j
    rw [hd,later,ch_0,one_mul]
    exact H.touched _ _ _ _ _ _ hl q

def Dim (z : H.Seed P) (D L : ℕ) (x : H.V) (i : Fin n) (h : ℕ) :=
  ∃ d : Fin n → ℤ, (∀ j, |d j| ≤ (D:ℤ)+h) ∧
    ∀ q : Fin P, ‖H.vec z i x d q‖ ≤ (L:ℝ)+8*h

theorem step_norm (h : H.Step x y a) (i : Fin n) (d d' : Fin n → ℤ)
    (he : ∀ j, d' j = d j + lead a j) (q : Fin P) :
    |‖H.vec z i y d' q‖ - ‖H.vec z i x d q‖| ≤ 8 := by
  have hh := (abs_norm_sub_norm_le _ _).trans (H.step_error (z := z) h i d d' he q)
  rwa [norm_mul,ch_norm,one_mul] at hh

theorem dim_next {i : Fin n} {u : ℕ} (h : H.Step x y a) (hx : H.Dim z D L x i u) :
    H.Dim z D L y i (u+1) := by
  obtain ⟨d,hd,he⟩ := hx
  refine ⟨fun j => d j + lead a j,fun j => ?_,fun q => ?_⟩
  · apply (abs_add_le _ _).trans
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact add_le_add (hd j) (lead_bound a j)
  have hh := (abs_le.mp (H.step_norm (z := z) h i d (fun j => d j + lead a j)
    (fun _ => rfl) q)).2
  push_cast
  linarith [he q]

theorem dim_prev {i : Fin n} {u : ℕ} (h : H.Step x y a) (hy : H.Dim z D L y i u) :
    H.Dim z D L x i (u+1) := by
  obtain ⟨d,hd,he⟩ := hy
  refine ⟨fun j => d j - lead a j,fun j => ?_,fun q => ?_⟩
  · apply (abs_sub _ _).trans
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact add_le_add (hd j) (lead_bound a j)
  have hh := (abs_le.mp (H.step_norm (z := z) h i (fun j => d j - lead a j) d
    (fun j => (sub_add_cancel _ _).symm) q)).1
  push_cast
  linarith [he q]

end Katznelson.FiniteRotation.Rows
end
