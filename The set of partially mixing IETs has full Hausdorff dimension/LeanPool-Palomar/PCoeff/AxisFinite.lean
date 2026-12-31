module

public import PCoeff.AxisUnion

/-! # Finite unions preserve horizontal measurability and stabilization -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ} {H₁ H₂ : Ω → ℝ}
    {B₁ B₂ : Ω → Prop} {γ : ℝ → Ω}
variable {J J₁ J₂ G₁ : Ω → Set ℝ}

theorem Clip.finite {ι : Type*} {R : ι → Ω → ℝ → Prop} (sl : Slice K η)
    {D : Set ι} (hd : D.Finite) (h : ∀ i ∈ D, Clip K η γ (fun b ↦ {y | R i b y})) :
    Clip K η γ (fun b ↦ {y | ∃ i ∈ D, R i b y}) := by
  induction D, hd using Set.Finite.induction_on with
  | empty => exact Clip.congr (Clip.pure sl γ False) fun _ _ ↦ by simp
  | @insert i D _ _ ih =>
    exact Clip.congr (Clip.or (h i (mem_insert i D))
      (ih fun j hj ↦ h j (mem_insert_of_mem _ hj)) sl) fun b y ↦ by simp

theorem Clip.any {ι : Type*} [Finite ι] {R : ι → Ω → ℝ → Prop} (sl : Slice K η)
    (h : ∀ i, Clip K η γ (fun b ↦ {y | R i b y})) :
    Clip K η γ (fun b ↦ {y | ∃ i, R i b y}) := by
  exact Clip.congr (Clip.finite (R:=R) sl finite_univ (fun i _ ↦ h i)) fun _ _ ↦ by simp

theorem Clip.ite {A U V : Ω → ℝ → Prop} (sl : Slice K η)
    (ha : Clip K η γ (fun b ↦ {y | A b y}))
    (hu : Clip K η γ (fun b ↦ {y | U b y})) (hv : Clip K η γ (fun b ↦ {y | V b y})) :
    Clip K η γ (fun b ↦ {y | if A b y then U b y else V b y}) := by
  refine Clip.congr (Clip.union (ha.inter hu) (Clip.inter (ha.compl sl) hv) sl) ?_
  intro b y
  by_cases h : A b y <;> simp [h]

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
