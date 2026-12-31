module

public import PCoeff.PathEarlier
public import PCoeff.PathChain

/-! # Endpoint transport for first excursions, with no bound on elapsed time -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


theorem Open.transport (ho : Open W P p x z l β u y t)
    (Z : Floor W p x z d P) (hd : 0 < d)
    (hx : Independent x) (hg : |p.jump x l| ≤ x l)
    (hf : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x l)) (hv : u+b ∈ Ico 0 (x l))
    (hy : y ∈ Ico 0 (height p z l)) (ht : 0 ≤ t)
    (hk : k < N) (hs : suite (x l) |p.jump x l| u a b N)
    {j : ℕ} (hb : b = -(j:ℝ)*p.jump x l) (ha : N*|a-b| < |p.jump x l|)
    {m : ℕ} (hm : a = m*s) (h₀ : Against β s) (hn : N*m ≤ M₂)
    (hc : P (L p x l+u) y ∉ Beam.lapse W |s| t M₂)
    (hc' : W.H.move b (P (L p x l+u) y) ∉ Beam.lapse W |s| t M₂) :
    W.V.move t (P (L p x l+u) y) ∉ miss W b (-(j:ℝ)*height p z l) := by
  have hb' : b = (↑(-(j:ℤ)):ℝ)*p.jump x l := by simpa using hb
  have he : -(j:ℝ)*height p z l = (↑(-(j:ℤ)):ℝ)*height p z l := by simp
  rw [he]
  refine Jet.transport Z le_rfl hu hv hy ht hk (by simpa [buffer] using hs) hb' ha ?_ hm hn hc hc'
  have ho' := ho.earlier Z hx hg hf hu hy ht hv (N:=j) (by rw [hb]; ring)
  rw [Z.along l _ _ _ hu hv (by rw [← height_roof]; exact hy)] at hc'
  intro o
  have h₁ := ho'.chain Z hd hx hg hf hv hy ht h₀ ((hs o).1.mem (abs_nonneg _)) hc'
    ((Nat.mul_le_mul_right m o.isLt.le).trans hn) (by rw [hm,Nat.cast_mul]; ring)
  have h₂ := ho.chain Z hd hx hg hf hu hy ht h₀ ((hs o).2.mem (abs_nonneg _)) hc
    ((Nat.mul_le_mul_right m (show o.val+1 ≤ N from o.isLt)).trans hn)
    (by rw [hm,Nat.cast_mul,Nat.cast_add,Nat.cast_one]; ring)
  rcases le_total (u+o.val*a+b) (u+(o.val+1)*a) with h|h
  · rw [max_eq_right h]; exact h₂
  rw [max_eq_left h]; exact h₁

end PathCost
end Riding
end Defect
end PMix.Fixed
