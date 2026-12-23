import Palomar.Solution

/-! A use of the modular certificate: three simultaneous moves,
including an unshifted floor in a possibly discontinuous factor.
The same set retains all the conclusions of the joint theorem. -/

open Witness Witness.Submission
noncomputable section
namespace UseCase

def moves (a b θ : ℝ) (i : Fin 3) : Time :=
  if i.val = 0 then fun n : ℤ => n^2
  else if i.val = 1 then fun n : ℤ => n * ⌊a * n⌋
  else fun n : ℤ => ⌊θ + b * (n^2 : ℤ)⌋

theorem admissible (a b θ : ℝ) (ht : 0 < θ) (hu : θ < 1) :
    ∀ i, Admissible (moves a b θ i) := by
  have sq : Admissible (fun n : ℤ => n^2) := by
    simpa only [pow_two, id_eq] using Admissible.ideal Admissible.var GP.var
  have fl : GP (fun n : ℤ => ⌊a * n⌋) := by
    simpa [lin] using GP.floor (k := 1) (fun _ => a) (fun _ => id) (fun _ => GP.var)
  intro i
  unfold moves
  split
  · exact sq
  split
  · exact Admissible.ideal Admissible.var fl
  · simpa [lin] using Admissible.floor (k := 1) θ ht hu (fun _ => b)
      (fun _ => fun n : ℤ => n^2) (fun _ => sq)

theorem colors {S : Set ℕ} (h : ColorReturns S)
    (a b θ : ℝ) (ht : 0 < θ) (hu : θ < 1) {r : ℕ} (c : ℤ → Fin r) (B : ℕ) :
    ∃ n ∈ S, B < n ∧ ∃ x : ℤ,
      c (x + (n : ℤ)^2) = c x ∧
      c (x + n * ⌊a * (n : ℝ)⌋) = c x ∧
      c (x + ⌊θ + b * (n : ℝ)^2⌋) = c x := by
  obtain ⟨n, hn, hB, x, hc⟩ := h _ (admissible a b θ ht hu) c B
  refine ⟨n,hn,hB,x,?_,?_,?_⟩
  · exact hc 0
  · simpa [moves] using hc 1
  · simpa [moves] using hc 2

universe v
theorem opens {S : Set ℕ} (h : AllOpenReturns.{v} S)
    (a b θ : ℝ) (ht : 0 < θ) (hu : θ < 1)
    {X : Type v} [TopologicalSpace X] [CompactSpace X] [Nonempty X] (R : X ≃ₜ X)
    (hd : ∀ x, Dense (Set.range (fun n : ℤ => (R ^ n) x)))
    (W : Set X) (ho : IsOpen W) (hw : W.Nonempty) (B : ℕ) :
    ∃ n ∈ S, B < n ∧ ∃ x ∈ W,
      (R ^ ((n : ℤ)^2)) x ∈ W ∧
      (R ^ ((n : ℤ) * ⌊a * (n : ℝ)⌋)) x ∈ W ∧
      (R ^ ⌊θ + b * (n : ℝ)^2⌋) x ∈ W := by
  obtain ⟨n,hn,hB,x,hx,hc⟩ := h _ (admissible a b θ ht hu) R hd W ho hw B
  refine ⟨n,hn,hB,x,hx,?_,?_,?_⟩
  · exact hc 0
  · simpa [moves] using hc 1
  · simpa [moves] using hc 2

theorem nonlinear (D : Periods) (η : ℝ) (hη : 0 < η) (hu : η < 1/2) :
    ∃ S, Conclusion.{0,0,v} D.clock η S ∧
    ∀ a b θ : ℝ, 0 < θ → θ < 1 →
      (∀ {r : ℕ} (c : ℤ → Fin r) (B : ℕ),
        ∃ n ∈ S, B < n ∧ ∃ x : ℤ,
          c (x + (n : ℤ)^2) = c x ∧
          c (x + n * ⌊a * (n : ℝ)⌋) = c x ∧
          c (x + ⌊θ + b * (n : ℝ)^2⌋) = c x) ∧
      (∀ {X : Type v} [TopologicalSpace X] [CompactSpace X] [Nonempty X] (R : X ≃ₜ X),
        (∀ x, Dense (Set.range (fun n : ℤ => (R ^ n) x))) →
        ∀ W : Set X, IsOpen W → W.Nonempty → ∀ B : ℕ,
        ∃ n ∈ S, B < n ∧ ∃ x ∈ W,
          (R ^ ((n : ℤ)^2)) x ∈ W ∧
          (R ^ ((n : ℤ) * ⌊a * (n : ℝ)⌋)) x ∈ W ∧
          (R ^ ⌊θ + b * (n : ℝ)^2⌋) x ∈ W) := by
  obtain ⟨S,h⟩ := inverseLimit.{0,v} D η hη hu
  refine ⟨S,h,?_⟩
  obtain ⟨_,_,_,_,hc,ho,_⟩ := h
  intro a b θ ht hf
  exact ⟨fun {_} => colors hc a b θ ht hf,
    fun {_} [_] [_] [_] => opens ho a b θ ht hf⟩

end UseCase
#print axioms UseCase.colors
#print axioms UseCase.opens
#print axioms UseCase.nonlinear
