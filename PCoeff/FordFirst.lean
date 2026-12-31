module

public import PCoeff.GlenCharge
public import PCoeff.EdgeMeas
public import PCoeff.RowPreserves

/-! # First arrivals from a marked earlier letter -/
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


namespace Ford
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}

open Glen
variable {D : Set ℝ} {m₂ : ℕ}


def First (p : Rows (Fin k)) (x : Fin k → ℝ) (D : Set ℝ)
    (l : Fin k) (U : List (Fin k)) (a b : ℝ) :=
  l ∉ U ∧ follows p x (l::U) (L p x l+a) b ∧ b ∈ D ∧
    ∀ m : ℕ, m < U.length → (p.iet x)^[m+1] (L p x l+a) ∉ D

theorem determined (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (h : follows p x U a b) (h' : follows p x V a c) (hl : U.length = V.length) :
    U = V := by
  induction U generalizing a V with
  | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | cons i U ih =>
    cases V with
    | nil => simp at hl
    | cons j V =>
      rw [follows] at h h'
      have he := piece_unique hx h.1 h'.1 (hp.2.2 i).1 (hp.2.2 j).1
      rw [he,ih h.2 h'.2 (by simpa using hl)]

theorem First.unique (h : First p x D l U a b) (h' : First p x D l V a c)
    (hp : p.Valid) (hx : ∀ i, 0 < x i) : U = V := by
  have hh : ∀ {U V b c}, First p x D l U a b → First p x D l V a c → V.length ≤ U.length := by
    intro U V b c h₁ h₂
    by_contra! he
    have ht := Edge.ending h₁.2.1
    rw [List.length_cons] at ht
    exact h₂.2.2.2 _ he (ht.symm ▸ h₁.2.2.1)
  have he := determined hp hx h.2.1 h'.2.1 (by
    rw [List.length_cons,List.length_cons,le_antisymm (hh h' h) (hh h h')])
  exact (List.cons.inj he).2

end Ford
end Riding
end Defect
end PMix.Fixed
