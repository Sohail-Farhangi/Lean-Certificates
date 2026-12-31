module

public import PCoeff.WakeApprox

/-! # Fitting all the tests with constants independent of the turn count -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]


def need (N : ℕ) : ℝ := (N:ℝ)*N + 3*(N:ℝ)+1

theorem fit {J : ℕ} (hk : k*J < N) (hd : 0 < d) (hg : 0 < |g|) (hl : |g| ≤ N*d)
    (hτ : 0 < τ) (ht : 3*τ ≤ t) (hJ : 3*t < J*τ)
    (hw : 10*(τ/h*|g|) < b) (hv : need N*d ≤ τ/h*|g|) :
    ∃ n : ℕ, 0 < n ∧ |n*g| ≤ (N+1)*d ∧ Fit k J (N*N) n b g h d t τ := by
  obtain ⟨m,n,s,hs,hm,hn,ha,hb⟩ := approx (by omega : 0 < N) hd hg hl
  refine ⟨n,hn,hb,hτ,ht,hJ,hw,N,m,s,hs,hk,Nat.mul_le_mul_left N hm,ha,?_⟩
  unfold radius buffer
  rw [abs_mul,Nat.abs_cast,hs]
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ N by exact_mod_cast hm) hd.le)
    (Nat.cast_nonneg (α:=ℝ) N)
  unfold need at hv
  linarith only [hl,hb,he,hv]

end Wake
end Riding
end Defect
end PMix.Fixed
