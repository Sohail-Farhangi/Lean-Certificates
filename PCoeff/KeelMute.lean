module

public import PCoeff.KeelRead
public import PCoeff.BarrierPrior

/-! # Signed displacements which omit a width -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed







namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Keel
variable {l : Fin k} {N : ℕ}


def Mute (x : Fin k → ℝ) (l : Fin k) (s : ℝ) :=
  ∃ a, Grid a ∧ a l = 0 ∧ x ⬝ᵥ a = s

theorem Mute.zero : Mute x l 0 :=
  ⟨0,⟨0,by ext; simp [integerRow]⟩,rfl,by simp⟩

theorem Mute.sub (ha : Mute x l a) (hb : Mute x l b) : Mute x l (a-b) := by
  obtain ⟨f,hf,h₁,rfl⟩ := ha
  obtain ⟨g,hg,h₂,rfl⟩ := hb
  exact ⟨f-g,hf.sub hg,by simp [h₁,h₂],dotProduct_sub ..⟩

theorem Mute.neg (ha : Mute x l a) : Mute x l (-a) := by
  simpa using Mute.zero.sub ha

theorem Mute.add (ha : Mute x l a) (hb : Mute x l b) : Mute x l (a+b) := by
  simpa using ha.sub hb.neg

theorem Mute.span (h : l ∉ U) : Mute x l (spanLen U x) := by
  refine ⟨vector U,vector_grid _,?_,(span_vector U x).symm⟩
  have he : Rauzy.visits U l = 0 := by
    induction U with
    | nil => rfl
    | cons i U ih =>
      simp only [List.mem_cons,not_or] at h
      rw [Rauzy.visits_cons,ite_eq_right (Ne.symm h.1),ih h.2,zero_add]
  simp [vector,he]

theorem Mute.entry (hs : Mute x l s) (hx : Independent x) (hf : Grid f)
    (he : x ⬝ᵥ f = s) : f l = 0 := by
  obtain ⟨a,ha,h₁,rfl⟩ := hs
  rwa [read_grid hx hf ha he]

end Keel
end Riding
end Defect
end PMix.Fixed
