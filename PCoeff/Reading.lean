module

public import PCoeff.WordTest

/-! # Reading blocks along a two-sided itinerary -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι X : Type*} {m n j : ℕ}


/-- A realization includes the two tails and any extra parameters used
to evaluate the hit. No uniqueness of a symbolic description is needed. -/
def Reads (letters : X → ℤ → ι) (x : X) (i : ℤ) (w : Word ι n) : Prop :=
  ∀ a : Fin n, letters x (i + (a.val:ℤ)) = w a

variable {letters : X → ℤ → ι} {x : X} {i : ℤ} {u : Word ι m} {v : Word ι n}

theorem Reads.split (h : Reads letters x i (Fin.append u v)) :
    Reads letters x i u ∧ Reads letters x (i+m) v := by
  constructor
  · intro a
    simpa using h (Fin.castAdd n a)
  intro a
  simpa [add_assoc] using h (Fin.natAdd m a)

theorem Reads.segment {w : Word ι n} (h : Reads letters x i w)
    {e : ℕ} (he : e + m ≤ n) :
    Reads letters x (i+e) (fun a : Fin m ↦ w ⟨e+a.val,by omega⟩) := by
  intro a
  simpa [add_assoc] using h ⟨e+a.val,by omega⟩

end Pressure
end PMix.Fixed
