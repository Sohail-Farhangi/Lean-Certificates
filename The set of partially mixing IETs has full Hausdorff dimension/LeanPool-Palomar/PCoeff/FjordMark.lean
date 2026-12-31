module

public import PCoeff.FerryBound
public import PCoeff.FerryFinish
public import PCoeff.WakeFork

/-! # Marks encountered between nearby initial offsets -/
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


namespace Fjord
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}


def Mark (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (β : Bool) (i : Fin k) (y u v c : ℝ) :=
  ∃ a ∈ Ioc u v, ∃ o, ∃ m : ℕ, (m:ℝ) ≤ c+1 ∧ Count x l β i o (0-a) m ∧
    ∃ r, W.V.move r (P (L p x i+a) y) = P (L p x o+0) 0

def Steady (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i j : Fin k) (y b t u v w : ℝ) :=
  ∀ a ∈ Icc u v, W.V.move t (P (L p x i+a) y) = P (L p x j+(w+(a-u))) b

theorem one (l i j : Fin k) : ∃ n : ℕ, n ≤ 1 ∧ enter l i j = (n:ℝ) := by
  unfold enter
  split
  · exact ⟨1,le_rfl,by simp⟩
  exact ⟨0,by decide,by simp⟩

theorem first (Z : Floor W p x z d P) (hg : |p.jump x l| ≤ x l)
    (hf : Facing β (L p x l) (R p x l)) (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x i))
    (ha : a ∈ Ioc u v) (he : R p x i+a = L p x j) (hc : 0 ≤ c) (y : ℝ) :
    Mark W P p x l β i y u v c := by
  have ha' : a ∈ Ico 0 (x i) := ⟨hu.1.trans ha.1.le,ha.2.trans_lt hv.2⟩
  have hb : (0:ℝ) ∈ Ico 0 (x j) := ⟨le_rfl,Z.widths j⟩
  rw [← add_zero (L p x j)] at he
  obtain ⟨n,hn,hn'⟩ := one l i j
  refine ⟨a,ha,j,n,?_,?_,_,Wake.next Z ha' he y⟩
  · have h₀ : (n:ℝ) ≤ 1 := by exact_mod_cast hn
    exact h₀.trans (le_add_of_nonneg_left hc)
  rw [← hn']
  exact crossing Z.valid Z.widths hg hf ha' hb he

end Fjord
end Riding
end Defect
end PMix.Fixed
