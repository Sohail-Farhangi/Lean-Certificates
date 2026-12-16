module
public import Katznelson.Defs

/-! Finite resampling by an injection. An experiment picks a set of
variables and replaces their values while keeping the old ones. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {Λ ι : Type} (e : ι ↪ Λ)

open Classical in
def put (z : Λ → Bool) (s : Finset ι) (l : Λ) : Bool :=
  decide (if l ∈ Set.range e then ∃ i ∈ s, e i = l else z l = true)

def readBits [Fintype ι] (z : Λ → Bool) := univ.filter fun i => z (e i) = true

theorem put_in (z : Λ → Bool) (s : Finset ι) (i : ι) :
    put e z s (e i) = true ↔ i ∈ s := by
  classical
  simp [put,e.injective.eq_iff]

theorem put_out (z : Λ → Bool) (s : Finset ι) (l : Λ) (h : l ∉ Set.range e) :
    put e z s l = z l := by
  simp [put,h]

variable [Fintype ι]

theorem restore (z : Λ → Bool) (s : Finset ι) :
    put e (put e z s) (readBits e z) = z := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    apply Bool.eq_iff_iff.mpr
    simp [put_in,readBits]
  rw [put_out _ _ _ _ h,put_out _ _ _ _ h]

theorem recover (z : Λ → Bool) (s : Finset ι) :
    readBits e (put e z s) = s := by
  ext i
  simp [readBits,put_in]

def exchange (q : (Λ → Bool) × Finset ι) := (put e q.1 q.2,readBits e q.1)

theorem exchange_inj : Function.Injective (exchange e) := by
  apply Function.Involutive.injective
  intro q
  simp only [exchange,restore,recover]

end Katznelson.FiniteRotation
end
