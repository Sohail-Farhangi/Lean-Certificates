module
public import Witness.PhasePalette
/-! A single new block controls all possible increments from the past. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

def Poly (p : MapB (Far ℝ)) : Prop := p ∅ = 0 ∧ ∃ d, Deg ∅ d p

def rise (p : MapB (Far ℝ)) (D : Block) : MapB (Far ℝ) :=
  fun E => p (D ∪ E) - p D

theorem phase_step (graphs : Graphs g) (hl : Rich g l) {P : Set (MapB (Far ℝ))}
    (hP : P.Finite) (h : ∀ p ∈ P, Poly p) (s : Block) (v : L)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ E, RightBlock g l s v δ E ∧ ∀ D ⊆ s, ∀ p ∈ P, CloseZ ε (p (D ∪ E) - p D) := by
  let Q := Set.image2 rise P (↑s.powerset)
  have hQ : Q.Finite := hP.image2 _ (finite_toSet _)
  have hp : ∀ q ∈ Q, q ∅ = 0 ∧ ∃ d, Deg s d q := by
    rintro _ ⟨p,hp,D,hd,rfl⟩
    obtain ⟨d,hh⟩ := (h p hp).2
    refine ⟨by simp [rise],d,?_⟩
    exact ((hh.translate (D := D) (by simp)).tail
      (union_subset (empty_subset _) (mem_powerset.mp hd))).sub (Deg.const (p D))
  obtain ⟨E,hE,hh⟩ := one_phase graphs hl hQ s hp v hd he
  exact ⟨E,hE,fun D hD p hp => hh (rise p D) ⟨p,hp,D,mem_powerset.mpr hD,rfl⟩⟩

def allowance (γ : ℝ) : ℕ → ℝ
  | 0 => γ/2
  | n+1 => (allowance γ n + γ)/2

theorem allowance_lt {γ : ℝ} (h : 0 < γ) (i : ℕ) : allowance γ i < γ := by
  induction i with
  | zero => rw [allowance]; linarith
  | succ i ih => rw [allowance]; linarith

theorem allowance_inc {γ : ℝ} (h : 0 < γ) (i : ℕ) : allowance γ i < allowance γ (i+1) := by
  rw [allowance]
  linarith [allowance_lt h i]

end Witness
