module

public import PCoeff.JetTrack

/-! # A first excursion cannot reuse an endpoint after the initial allowance -/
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


namespace Jet
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}


def Clear (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (y t τ v : ℝ) :=
  ∀ a ∈ Ioc τ t, ∀ b ∈ Ico 0 (x i), W.V.move a (P (L p x i+v) y) = P (L p x i+b) y →
    ∃ n : ℤ, b-v = n*p.jump x i

def Seen (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (y t τ ρ c : ℝ) (l : Fin k) :=
  ∃ r ∈ Ioc (0:ℝ) t, W.V.move r (P (L p x i+c) y) = P (L p x l) 0 ∧
    ∃ v, |v-c| ≤ ρ ∧ Track W P p x i y c v r ∧ Clear W P p x i y t τ v

theorem Track.limit (Z : Floor W p x z d P)
    (hy : y ∈ Ico 0 (height p z i)) (ht : Track W P p x i y c v r)
    (hc : Clear W P p x i y t τ v) (hw : room (x i) ρ u) (hv : |v-c| ≤ ρ)
    (ha : a ∈ Ioc (0:ℝ) t) (hb : a < r)
    (he : W.V.move a (P (L p x i+c) y) = P (L p x i+u) y) : a ≤ τ ∨ ∃ n : ℤ, u-c = n*p.jump x i := by
  apply or_iff_not_imp_left.mpr
  intro hh
  have hu := hw.mem ((abs_nonneg _).trans hv)
  have hu' := (hw.shift (e':=0) (a:=v-c) (by rwa [add_zero])).mem le_rfl
  have h₁ := ht a ⟨ha.1.le,hb⟩
  rw [he] at h₁
  rw [height_roof] at hy
  obtain ⟨n,hn⟩ := hc _ ⟨lt_of_not_ge hh,ha.2⟩ _ hu' (h₁.symm.trans (Z.along _ _ _ _ hu hu' hy))
  exact ⟨n,by linarith only [hn]⟩

end Jet
end Riding
end Defect
end PMix.Fixed
