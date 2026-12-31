module

public import PCoeff.WakePropagate

/-! # Selecting positive powers by a bounded rational approximation -/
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


theorem approx_pos (hN : 0 < N) (hd : 0 < d) (hg : 0 < g) (hl : g ≤ N*d) :
    ∃ m n : ℕ, m ≤ N ∧ 0 < n ∧ N*|m*d-n*g| < g ∧ n*g ≤ (N+1)*d := by
  obtain ⟨j,l,hl₁,hl₂,ha⟩ := Torus.close_mod hN (d/g)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have he : (N:ℝ)*|l*d-j*g| < g := by
    rw [show (l:ℝ)*d-j*g = (l*(d/g)-j)*g by field_simp,
      abs_mul,abs_of_pos hg,← mul_assoc]
    apply mul_lt_of_lt_one_left hg
    rw [mul_comm]
    exact (lt_div_iff₀ hN').mp ha
  have h₁ : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have h₂ : (l:ℝ) ≤ N := by exact_mod_cast hl₂
  have h₃ : |l*d-j*g| < d := lt_of_mul_lt_mul_left (he.trans_le hl) hN'.le
  have hj : 0 < j := by
    by_contra! hj
    have h₀ : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    linarith only [mul_nonpos_of_nonpos_of_nonneg h₀ hg.le,
      (abs_lt.mp h₃).2,le_mul_of_one_le_left hd.le h₁]
  refine ⟨l.toNat,j.toNat,by omega,by omega,?_⟩
  have hl' : (l.toNat:ℝ) = l := by norm_cast; omega
  have hj' : (j.toNat:ℝ) = j := by norm_cast; omega
  rw [hl',hj']
  exact ⟨he,by linarith only [(abs_lt.mp h₃).1,mul_le_mul_of_nonneg_right h₂ hd.le]⟩

theorem approx (hN : 0 < N) (hd : 0 < d) (hg : 0 < |g|) (hl : |g| ≤ N*d) :
    ∃ m n : ℕ, ∃ s : ℝ, |s| = d ∧ m ≤ N ∧ 0 < n ∧
      N*|m*s-n*g| < |g| ∧ |n*g| ≤ (N+1)*d := by
  obtain ⟨m,n,hm,hn,ha,hb⟩ := approx_pos hN hd hg hl
  rcases le_total 0 g with h|h
  · rw [abs_of_nonneg h] at ha hb
    exact ⟨m,n,d,abs_of_pos hd,hm,hn,by rwa [abs_of_nonneg h],
      by rwa [abs_mul,Nat.abs_cast,abs_of_nonneg h]⟩
  refine ⟨m,n,-d,by rw [abs_neg,abs_of_pos hd],hm,hn,?_,by rwa [abs_mul,Nat.abs_cast]⟩
  rw [abs_of_nonpos h] at ha ⊢
  rwa [show (m:ℝ)*(-d)-n*g = -((m:ℝ)*d-n*(-g)) by ring,abs_neg]

end Wake
end Riding
end Defect
end PMix.Fixed
