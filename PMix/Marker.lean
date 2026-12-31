module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Linarith

/-! # Unbordered markers and factorization at repeated cuts -/
@[expose] public section
namespace PMix.Marker
variable {α β : Type*} {P v t w : List α}

def Clean (P : List α) : Prop :=
  ∀ v t, v ≠ [] → v ++ P = P ++ t → ∃ w, v = P ++ w

theorem cancel_long {A B C D : List α} (h : A ++ B = C ++ D)
    (hc : C.length ≤ A.length) : ∃ w, A = C ++ w ∧ D = w ++ B := by
  induction C generalizing A with
  | nil => exact ⟨A,rfl,h.symm⟩
  | cons c C ih =>
    cases A with
    | nil => simp at hc
    | cons a A =>
      obtain ⟨rfl,he⟩ := List.cons.inj h
      obtain ⟨w,rfl,hh⟩ := ih he (Nat.le_of_succ_le_succ hc)
      exact ⟨w,rfl,hh⟩

theorem Clean.of_map (f : α → β) (h : Clean (P.map f)) : Clean P := by
  intro u t hu he
  have hm := congrArg (List.map f) he
  rw [List.map_append,List.map_append] at hm
  obtain ⟨w,hw⟩ := h _ _ (by simpa using hu) hm
  have hl := congrArg List.length hw
  rw [List.length_append,List.length_map,List.length_map] at hl
  obtain ⟨z,hz,_⟩ := cancel_long he (by omega)
  exact ⟨_,hz⟩

theorem overlap_eq (he : v ++ P = P ++ t) (i : ℕ)
    (hi : i < P.length) (hv : v.length ≤ i) :
    P[i] = P[i-v.length]'(by omega) := by
  have hf : (v ++ P)[i]'(by simp; omega) = (P ++ t)[i]'(by simp; omega) := by
    simp only [he]
  rwa [List.getElem_append_right hv,List.getElem_append_left hi,eq_comm] at hf

theorem clean_of_marker (P : List α) (a b : α) (hne : a ≠ b) (n : ℕ)
    (hn : n < P.length) (hl : P.length ≤ 2*n)
    (hpre : ∀ i, ∀ hi : i < n, P[i]'(by omega) = a)
    (hmid : P[n] = b) (hend : P[P.length-1]'(by omega) = b) : Clean P := by
  intro v t hv he
  by_cases h : P.length ≤ v.length
  · obtain ⟨z,hz,_⟩ := cancel_long he h
    exact ⟨z,hz⟩
  have hv' := List.length_pos_of_ne_nil hv
  exfalso
  apply hne
  rcases le_total v.length n with h₁|h₁
  · have hh := overlap_eq he n hn h₁
    exact (hpre (n - v.length) (by omega)).symm.trans (hh.symm.trans hmid)
  · have hh := overlap_eq he (P.length-1) (by omega) (by omega)
    exact (hpre (P.length-1-v.length) (by omega)).symm.trans (hh.symm.trans hend)

theorem clean_replicate {a b : α} (hne : a ≠ b) {n : ℕ}
    (v : List α) (hl : v.length+2 ≤ n) :
    Clean (List.replicate n a ++ b::v ++ [b]) := by
  apply clean_of_marker _ a b hne n (by simp) (by simp; omega)
  · intro i hi
    rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simpa using hi),
      List.getElem_replicate]
  · rw [List.getElem_append_left (by simp),List.getElem_append_right (by simp)]
    simp
  · rw [List.getElem_append_right (by simp)]
    simp

theorem Clean.break_at (hc : Clean P) (he : v ++ P = w ++ P ++ t)
    (hl : w.length < v.length) :
    ∃ z, v = w ++ P ++ z := by
  rw [List.append_assoc] at he
  obtain ⟨u,hu,hh⟩ := cancel_long he hl.le
  have hn : u ≠ [] := by
    rintro rfl
    rw [hu,List.append_nil] at hl
    omega
  obtain ⟨z,hz⟩ := hc _ _ hn hh.symm
  exact ⟨z,by rw [hu,hz,List.append_assoc]⟩

end PMix.Marker
