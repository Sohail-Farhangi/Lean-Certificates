module

public import PCoeff.Reading

/-! # Possible hits, forced hits and the two finite languages -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι X : Type*} {m n j : ℕ}


structure Window (ι X : Type*) where
  letters : X → ℤ → ι
  full : ∀ {n} (w : Word ι n), ∃ x i, Reads letters x i w
  hit : X → ℤ → Prop
  guard : ∀ j, Word ι (2*j+1) → Prop

namespace Window
variable (W : Window ι X)

def safe (n : ℕ) : Set (Word ι n) :=
  {w | ∀ x i, Reads W.letters x i w → ∀ a : ℕ, a < n → ¬W.hit x (i+a)}

def possible (j : ℕ) (w : Word ι (2*j+1)) :=
  ∃ x i, Reads W.letters x i w ∧ W.hit x (i+j)

def forced (j : ℕ) (w : Word ι (2*j+1)) :=
  W.guard j w ∧ ∀ x i, Reads W.letters x i w → W.hit x (i+j)

def bad (j : ℕ) : Set (Word ι (2*j+1)) :=
  {w | W.possible j w ∧ ¬ W.forced j w}

def allow (n : ℕ) : Set (Word ι n) :=
  {w | ∀ e j : ℕ, ∀ he : e+(2*j+1) ≤ n,
    ¬W.forced j (fun a ↦ w ⟨e+a.val,by omega⟩)}

theorem safe_allow (n : ℕ) : W.safe n ⊆ W.allow n := by
  intro w hw e j he hf
  obtain ⟨x,i,hi⟩ := W.full w
  have hh := hf.2 x _ (hi.segment he)
  exact hw x i hi (e+j) (by omega) (by simpa [add_assoc] using hh)

theorem append_safe {u : Word ι m} {v : Word ι n} (hu : u ∈ W.safe m) (hv : v ∈ W.safe n) :
    Fin.append u v ∈ W.safe (m+n) := by
  intro x i hr a ha
  rcases lt_or_ge a m with hl|hl
  · exact hu x i hr.split.1 a hl
  have h := hv x (i+m) hr.split.2 (a-m) (by omega)
  rwa [show i+(m:ℤ)+((a-m:ℕ):ℤ) = i+a by omega] at h

end Window
end Pressure
end PMix.Fixed
