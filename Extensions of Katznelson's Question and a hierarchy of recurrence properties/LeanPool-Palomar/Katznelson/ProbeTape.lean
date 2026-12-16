module
public import Katznelson.ProbeMove

/-! The finite word determines the exact drift and low displacement, while the high coordinate is followed with at most linear error. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

abbrev Tape (q : Axis r m → ℕ) (d L : ℕ) (I : Type) := Fin L → Letter q d I

def symbol (z : Tape q d L I) (i : ℕ) : Letter q d I := if hi : i < L then z ⟨i,hi⟩ else (none,none)

def track (s : ℕ) (x : Grid q) (z : Tape q d L I) : ℕ → Grid q
  | 0 => x
  | i+1 => track s x z i + delta s (symbol z i).1

def disp (z : Tape q d L I) : ℕ → I → ℤ
  | 0 => 0
  | i+1 => disp z i + Channels.weight (symbol z i).2

variable {f : ℕ → Grid q × Y} {e : ℕ → ℝ} {z : Tape q d L I}

def Explains (s M W R : ℕ) (u : Y → Grid q) (a : I → Y) (c : I → ℝ)
    (f : ℕ → Grid q × Y) (e : ℕ → ℝ) (z : Tape q d L I) :=
  ∀ i < L, Move s M W R u a c (f i) (f (i+1)) (e i) (symbol z i)

theorem describe (h : Tolls.Travels (Road s d M W R u a c) f e L) :
    ∃ z : Tape q d L I, Explains s M W R u a c f e z := by
  choose z hz using fun i : Fin L => (h i i.isLt).1
  exact ⟨z,fun i hi => by simpa [symbol,hi] using hz ⟨i,hi⟩⟩

theorem Explains.trace (h : Explains s M W R u a c f e z) (i : ℕ) (hi : i ≤ L) :
    Near (f i).1 (track s (f 0).1 z i) (i * (4/(M:ℝ))) ∧
    (f i).2 = (f 0).2 + span (disp z i) a ∧
    Tolls.drift e i = span (disp z i) c ∧ length (disp z i) ≤ i := by
  induction i with
  | zero => simpa [disp,track,span] using near_self (f 0).1
  | succ i ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    obtain ⟨h₅,h₆,h₇,_⟩ := h i hi
    rw [disp,span_add,span_add,Tolls.drift_succ,h₇,h₆,h₂,h₃,add_assoc]
    refine ⟨?_,rfl,rfl,(length_add _ _).trans (Nat.add_le_add h₄ (weight_le _))⟩
    intro j
    have ha := h₁.translate (delta s (symbol z i).1) j
    rw [track,Nat.cast_succ,add_mul,one_mul,add_comm _ (4/(M:ℝ))]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h₅ j) ha)

end Katznelson.Probes
end
