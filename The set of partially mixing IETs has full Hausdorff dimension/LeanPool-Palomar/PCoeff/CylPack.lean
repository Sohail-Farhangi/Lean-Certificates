module

public import PCoeff.Plane
public import PCoeff.ChartFace

/-! # Volume of the cylinders meeting a sampled ball -/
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
variable {ι α : Type*} [Fintype ι] {P : Law ι} {G : Gauge α} {y : ι → Space d}
  {B A L p δ V : ℝ} {j n q : ℕ}

namespace Plane
variable (T : Plane G d)


def cost := T.Z * (T.D+1)^(d-1)
theorem cost_nn : 0 ≤ T.cost :=
  mul_nonneg T.constant (pow_nonneg (add_nonneg T.bound zero_le_one) _)

def fast (T : Plane G d) (L : ℝ) := 8*log 2 ≤ T.a*L

theorem shrink (hf : T.fast L) (hq : L*j ≤ q) :
    exp (-T.a*q) ≤ rad j := by
  rw [rad_formula,exp_le_exp]
  unfold fast at hf
  linarith only [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg j : (0:ℝ) ≤ j),
    mul_le_mul_of_nonneg_left hq T.positive.le]

omit [Fintype ι] in
theorem pack (hf : T.fast L) (hq : L*j ≤ q)
    (f : ι → Word α q) (hy : ∀ i, y i ∈ T.tile (f i)) (x : Space d) :
    G.mass (f '' {i | ‖y i - x‖ ≤ rad j}) G.b ≤ T.cost * rad j^(d-1) := by
  have hd := T.bound
  have hr := rad_pos j
  unfold cost
  rw [mul_assoc,← mul_pow]
  refine T.volume _ x _ (by positivity) ?_
  rintro _ ⟨i,hi,rfl⟩ z hz
  have h₁ : ‖y i - x‖ ≤ rad j := hi
  have h₂ := (T.diameter _ z hz (y i) (hy i)).trans
    (mul_le_mul_of_nonneg_left (T.shrink hf hq) hd)
  exact (norm_sub_le_norm_sub_add_norm_sub z (y i) x).trans
    ((add_le_add h₂ h₁).trans_eq (by ring))

def ReadsAt (P : Law ι) (y : ι → Space d) (T : Plane G d) (p L B A : ℝ) (j : ℕ) :=
  ∃ q : ℕ, L*j ≤ q ∧ (q:ℝ) ≤ L*j+B ∧ ∃ f : ι → Word α q,
    (∀ w, P.prob {i | f i = w} ≤ A * G.wt p w) ∧ (∀ i, y i ∈ T.tile (f i))

theorem face (hT : Tilt G L p) (hA : 1 ≤ A)
    (hL : 8*log 2*((d-1:ℕ):ℝ) ≤ L) (hf : T.fast L)
    (c : ∀ j < n, ReadsAt P y T p L B A j) :
    Face P y (rad n) ((2:ℝ)^n * inflate d (A*volumeCharge G p B T.cost)) := by
  refine chart_face hT T.cost_nn hA hL ?_
  intro j hj
  obtain ⟨q,hq,hq',f,hf',hy⟩ := c j hj
  exact ⟨⟨q,hq,hq',f,hf',T.pack hf hq f hy⟩⟩

end Plane

end Radial

end PMix.Fixed
