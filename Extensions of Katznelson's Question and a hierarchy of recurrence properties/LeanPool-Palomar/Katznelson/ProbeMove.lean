module
public import Katznelson.ProbeSites

/-! Every admitted move has a short description in both orientations. Positive charge is possible only in the enlarged active region. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

abbrev Letter (q : Axis r m → ℕ) (d : ℕ) (I : Type) := Symbol (Ticket q d) × Symbol I

def delta (s : ℕ) : Symbol (Ticket q d) → Grid q
  | none => 0
  | some (b,w) => if b then fallback s w else - fallback s w

def Active (R W : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q × Y) :=
  ∃ v, length v ≤ W ∧ Low R (x.1 + u (x.2 + span v a))

def Move (s M W R : ℕ) (u : Y → Grid q) (a : I → Y) (c : I → ℝ)
    (x y : Grid q × Y) (e : ℝ) (b : Letter q d I) :=
  Near y.1 (x.1 + delta s b.1) (4/(M:ℝ)) ∧
  y.2 = x.2 + span (Channels.weight b.2) a ∧ e = span (Channels.weight b.2) c ∧
  (0 < e → Active R W u a x)

def Road (s d M W R : ℕ) (u : Y → Grid q) (a : I → Y) (c : I → ℝ)
    (x y : Grid q × Y) (e : ℝ) :=
  (∃ b : Letter q d I, Move s M W R u a c x y e b) ∧
  ∃ b : Letter q d I, Move s M W R u a c y x (-e) b

omit [Fintype I] in
theorem weight_neg (j : I) : Channels.weight (some (false,j)) = -Channels.weight (some (true,j)) := by
  funext i
  by_cases h : i = j
  · subst i; simp [Channels.weight]
  simp [Channels.weight,Pi.single_eq_of_ne h]

theorem weight_le (j : Symbol I) : length (Channels.weight j) ≤ 1 := by
  rcases j with _|⟨b,i⟩
  · simp [Channels.weight]
  cases b <;> simp [Channels.weight,length_single]

theorem bounded (hc : ∀ i, |c i| ≤ 1) (x y : Grid q × Y) (e : ℝ)
    (h : Road s d M W R u a c x y e) : |e| ≤ 1 := by
  obtain ⟨b,_,_,he,_⟩ := h.1
  rw [he]
  apply (cost_abs hc _).trans
  exact_mod_cast weight_le b.2

theorem reverse (x y : Grid q × Y) (e : ℝ)
    (h : Road s d M W R u a c x y e) : Road s d M W R u a c y x (-e) :=
  ⟨h.2,by rw [neg_neg]; exact h.1⟩

end Katznelson.Probes
end
