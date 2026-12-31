module

public import PCoeff.RillPlus

/-! # Integral absolute classes, including signed combinations -/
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


namespace Rill
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}

variable {v₁ v₂ : Fin k → ℝ} {m₀ : ℕ}


def Coded (p : Rows (Fin k)) (f : Fin k → ℝ) :=
  ∃ U V, row p f = row p (vector U) - row p (vector V)

theorem coded (hu : height p f = height p (vector U)) : Coded p f := by
  have hz : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,PMix.Rauzy.visits]
  exact ⟨U,[],by rw [hz,map_zero,sub_zero]; exact hu⟩

theorem coded_zero (p : Rows (Fin k)) : Coded p 0 :=
  ⟨[],[],by rw [map_zero,sub_self]⟩

theorem Coded.plus (h : Coded p f) (h' : Coded p v₁) : Coded p (f+v₁) := by
  obtain ⟨U,V,he⟩ := h
  obtain ⟨B,C,hf⟩ := h'
  refine ⟨U++B,V++C,?_⟩
  rw [append_vector,append_vector,map_add,he,hf,map_add,map_add]
  abel

theorem Coded.neg (h : Coded p f) : Coded p (-f) := by
  obtain ⟨U,V,he⟩ := h
  exact ⟨V,U,by rw [map_neg,he,neg_sub]⟩

theorem Coded.mul (h : Coded p f) (m : ℕ) : Coded p ((m:ℝ) • f) := by
  induction m with
  | zero => rw [Nat.cast_zero,zero_smul]; exact coded_zero p
  | succ m ih =>
    rw [Nat.cast_succ,add_smul,one_smul]
    exact ih.plus h

end Rill
end Riding
end Defect
end PMix.Fixed
