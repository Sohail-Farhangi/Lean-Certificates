module

public import PCoeff.JetMatch

/-! # Transporting the pole comparison over a free excursion -/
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


theorem transport (Z : Floor W p x z d P) (hτ : 0 ≤ τ)
    (hu : u ∈ Ico 0 (x i)) (hv : u+b ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t)
    (hk : k < N) (hs : suite (x i) (buffer |p.jump x i| (height p z i) τ) u a b N)
    {j : ℤ} (hb : b = j*p.jump x i) (ha : N*|a-b| < |p.jump x i|)
    (hf : Free W P p x i y t τ u a b N)
    {m : ℕ} (hm : a = m*s) (hn : N*m ≤ M₂)
    (hc : P (L p x i+u) y ∉ Beam.lapse W |s| t M₂)
    (hc' : W.H.move b (P (L p x i+u) y) ∉ Beam.lapse W |s| t M₂) :
    W.V.move t (P (L p x i+u) y) ∉ miss W b (j*height p z i) := by
  have he : 0 ≤ buffer |p.jump x i| (height p z i) τ := by
    unfold buffer; have hh := Z.high i; positivity
  obtain ⟨l,hl⟩ := match_color Z hτ hy ht hk hs hb ha hf
  have hy' := hy
  rw [height_roof] at hy'
  rw [Z.along i _ _ _ hu hv hy'] at hc'
  have h₁ := shade Z hv ((hs l).1.mem he) hy hc'
    ((Nat.mul_le_mul_right m l.isLt.le).trans hn) (s:=s) rfl
    (by rw [hm,Nat.cast_mul]; ring)
  have h₂ := shade Z hu ((hs l).2.mem he) hy hc
    ((Nat.mul_le_mul_right m (show l.val+1 ≤ N from l.isLt)).trans hn) (s:=s) rfl
    (by rw [hm,Nat.cast_mul,Nat.cast_add,Nat.cast_one]; ring)
  have he' := color_eq.mp (h₂.trans (h₁.trans hl).symm)
  rw [add_sub_cancel_left] at he'
  apply not_not.mpr
  show W.H.move b _ = W.V.move _ _
  rw [he',← W.V.add,add_comm t,W.V.add]
  rw [hb] at hv ⊢
  rw [signed_roll Z hu hv y]

end Jet
end Riding
end Defect
end PMix.Fixed
