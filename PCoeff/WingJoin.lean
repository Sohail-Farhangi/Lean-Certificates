module

public import PCoeff.ThreadClip
public import PCoeff.ThreadAvailable

/-! # Two admissible rays around one arbitrary special word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

def Joined (Y : ℤ → Box S) : Prop :=
  ∀ b : Bool, ∃ ω ∈ W.allows b, Along Y W.item (if b then 0 else 1) b ω

def Ordinary (s : ℤ) (m : ℕ) := s+m ≤ 0 ∨ 1 ≤ s

def op (S : Shining π) := S.base.bundle (id : Box S → Box S)
def prod (Y : ℤ → Box S) (s : ℤ) (m : ℕ) := multiply (op S) (clip Y s m)

theorem outside (h : W.Joined Y) (hs : Ordinary s m) :
    ∃ b ω, ω ∈ W.allows b ∧ ∃ j,
      clip Y s m = (readWord b (Window.segment ω j m)).map W.item := by
  rcases hs with hs|hs
  · obtain ⟨ω,hω,he⟩ := h true
    refine ⟨true,ω,hω,(-s-m).toNat,?_⟩
    have hh := he.clip_read (-s-m).toNat m
    simpa only [startAt,ite_true,show 0-(((-s-m).toNat : ℕ):ℤ)-m = s by omega] using hh
  obtain ⟨ω,hω,he⟩ := h false
  refine ⟨false,ω,hω,(s-1).toNat,?_⟩
  simpa only [startAt,Bool.false_eq_true,ite_false,
    show 1+(((s-1).toNat : ℕ):ℤ) = s by omega] using he.clip_read (s-1).toNat m

end Wings

end Thread

end PMix.Fixed
