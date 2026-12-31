module

public import PCoeff.RadialGrid

/-! # Disjoint balls above a separated family of normalized points -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


def points (H b : ℝ) (E : Finset (Space d)) (z : E × Fin (levels b)) :=
  closedBall (radial H b z.2 • z.1.val) b

def apart (b : ℝ) (E : Finset (Space d)) :=
  (E : Set (Space d)).Pairwise (fun x y ↦ 2*b < dist x y)

def across (s : Set (Space d)) (H : ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, |a-b| ≤ H*‖a • x - b • y‖

variable {E : Finset (Space d)}

theorem separate (hH : 1 ≤ H) (hb : 0 < b) (hs : across s H)
    (he : (E : Set _) ⊆ s) (hp : apart b E) :
    Pairwise (Function.onFun Disjoint (points H b E)) := by
  rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩ hij
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have h : ‖radial H b i • x-radial H b j • y‖ ≤ 2*b := by
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle _ z _).trans (add_le_add
      (by rw [dist_comm]; exact mem_closedBall.mp hz) (mem_closedBall.mp hz'))
  have heq := grid_inj hH hb ((hs x (he hx) y (he hy) _ _).trans
    (mul_le_mul_of_nonneg_left h (zero_le_one.trans hH)))
  subst j
  have hr := (scalars hH hb i).1
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hr)] at h
  have hd := (le_mul_of_one_le_left (norm_nonneg _) hr).trans h
  rw [← dist_eq_norm] at hd
  by_cases e : x = y
  · subst y
    exact hij rfl
  exact (hp hx hy e).not_ge hd

theorem point_volume (x : Space d) (hb : 0 ≤ b) :
    volume.real (closedBall x b) = (2*b)^d := by
  rw [measureReal_def,Real.volume_pi_closedBall _ hb,Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]

end Upper

end Radial

end PMix.Fixed
