module

public import PCoeff.SingleSite
public import PCoeff.AtCut

/-! # Distinct sites cannot coalesce before the stopping threshold -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}


structure Gap (A : Charts G d) (D : ι → Site α) (W B : ℝ) where
  region : Set (Space d)
  inner : region ⊆ A.X
  inside : A.x₀ ∈ region
  step : ∀ i a, ∀ z ∈ region, A.forward ((D i).word a) z ∈ region
  length : ∀ i a, G.roof _ ((D i).word a) ≤ B
  separated : ∀ i a b, a ≠ b → ∀ y ∈ region, ∀ z ∈ region,
    A.C * 2 * exp (-2*W) <
      dist (A.forward ((D i).word a) y) (A.forward ((D i).word b) z)

variable {W B : ℝ}

theorem width_cons (i : ι) (l : List ι) (x : Choices D) :
    A.width (i::l) x = A.forward ((D i).word (x i)) (A.width l x) := by
  rw [show i::l = [i]++l by rfl,A.width_add,run_one (fun w ↦ A.forward w (A.width l x))]

variable {A} (Z : Gap A D W B)

theorem Gap.member (l : List ι) (x : Choices D) : A.width l x ∈ Z.region := by
  induction l with
  | nil =>
    have he : A.width [] x = A.x₀ := A.f_unit (run D x []) _ A.xmem
    rw [he]
    exact Z.inside
  | cons i l ih =>
    rw [width_cons]
    exact Z.step _ _ _ ih

theorem before {x y : Choices D} (h : run D x l = run D y l)
    (hs : G.roof _ (run D x l) ≤ (n:ℝ)/2-W)
    (hc : dist (A.width (l++m) x) (A.width (l++m) y) ≤ bsize n) :
    dist (A.width m x) (A.width m y) ≤ A.C*2*exp (-2*W) := by
  rw [width_add,width_add,← h] at hc
  have h₀ := zero_lt_one.trans_le A.ge
  refine (A.inverse (run D x l) _ (A.width_mem m x) _ (A.width_mem m y)).trans ?_
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg h₀.le (exp_pos (2 * G.roof _ (run D x l))).le)).trans ?_
  unfold bsize
  rw [mul_mul_mul_comm A.C, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

include Z in
theorem next_eq {x y : Choices D} {i : ι}
    (h : run D x l = run D y l)
    (hs : G.roof _ (run D x l) ≤ (n:ℝ)/2-W)
    (hc : dist (A.width (l++i::m) x) (A.width (l++i::m) y) ≤ bsize n) :
    x i = y i := by
  by_contra he
  have hb := before h hs hc
  rw [width_cons,width_cons] at hb
  exact (Z.separated i _ _ he _ (Z.member m x) _ (Z.member m y)).not_ge hb

end Charts

end Radial

end PMix.Fixed
