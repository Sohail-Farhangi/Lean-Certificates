module

public import PCoeff.ChimeTransfer

/-! # A zero-entry link cannot move within a strip of one jump -/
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


namespace Chime
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}


theorem same (Z : Floor W p x z d P) (hx : Independent x) (hg : |p.jump x i| ≤ x i)
    (hp : Keel.Facing β (L p x i) (R p x i))
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i)) (hr : 0 ≤ r)
    (hu' : u ∈ Ico a (a+|p.jump x i|)) (hv' : v ∈ Ico a (a+|p.jump x i|))
    (h : Run W P p x i β u v r 0) : u = v ∧ r = 0 := by
  have hz : (0:ℝ) ∈ Ico 0 (height p z i) := ⟨le_rfl,Z.high _⟩
  obtain ⟨c,_,hc,ht⟩ := Meter.clocked Z hg hp hu hz hv hz hr h.1
  obtain ⟨_,n,he,h₀⟩ := ht (Count.unique hx hc h.2) rfl
  have hh : |v-u| < |p.jump x i| := by
    rw [abs_lt]
    constructor <;> linarith only [hu'.1,hv'.1,hu'.2,hv'.2]
  rw [he,abs_mul,Nat.abs_cast] at hh
  have hn : n = 0 := by
    by_contra! hn
    exact hh.not_ge (le_mul_of_one_le_left (abs_nonneg _) (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
  rw [hn,Nat.cast_zero,zero_mul] at he h₀
  exact ⟨(sub_eq_zero.mp he).symm,by simpa using h₀⟩

end Chime
end Riding
end Defect
end PMix.Fixed
