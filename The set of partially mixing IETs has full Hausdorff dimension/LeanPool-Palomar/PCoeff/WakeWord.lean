module

public import PCoeff.WakeCarry

/-! # Representing a positive power by a word and an induced multiple -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}


theorem word (M₀ : List (Arrow (Fin k))) (i : Fin k) (n : ℕ) :
    ∃ U, vector U = (n:ℝ) • pole M₀ i := by
  induction n with
  | zero => exact ⟨[],by ext; simp [vector,PMix.Rauzy.visits]⟩
  | succ n ih =>
    obtain ⟨U,hu⟩ := ih
    exact ⟨U ++ itinerary M₀ i,by
      rw [append_vector,transported,vector_one,hu,Nat.cast_succ,add_smul,one_smul]; rfl⟩

theorem power (h : Walk p M₀ r₀) (hn : 0 < n₁) :
    multiple r₀ (undo M₀ ((n₁:ℝ) • pole M₀ i)) i := by
  refine ⟨n₁,hn,?_⟩
  rw [pole,← Matrix.mulVec_smul,cancel' h]
  exact map_smul (row r₀) (n₁:ℝ) (Pi.single i 1)

end Wake
end Riding
end Defect
end PMix.Fixed
