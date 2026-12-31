module

public import PCoeff.GleamLimits

/-! # An interior trimming which separates the next narrow letter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}


def fence (j w : Fin k) (u : ℝ) (x : Fin k → ℝ) :=
  ∀ m, m ≠ w → 4*u*x m < x j

def barrier (i j w : Fin k) (u : ℝ) (x : Fin k → ℝ) :=
  fence j w u x ∧ ∀ m, m ≠ j → x j ≤ x m ∧ x i ≤ size u * x m

def torch (p : Rows (Fin k)) (i j w : Fin k) (δ u : ℝ) :=
  {y ∈ lamp p i j w δ u | barrier i j w u y.1}

theorem fence_meas (j w : Fin k) (u : ℝ) : MeasurableSet {x | fence j w u x} := by
  simp only [fence,ofPred_forall]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_const.mul (measurable_pi_apply m)) (measurable_pi_apply j)

theorem barrier_meas (i j w : Fin k) (u : ℝ) : MeasurableSet {x | barrier i j w u x} := by
  unfold barrier
  simp only [ofPred_and,ofPred_forall]
  exact (fence_meas j w u).inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply m)).inter
      (measurableSet_le (measurable_pi_apply i) (measurable_const.mul (measurable_pi_apply m))))

theorem Corner.fence (h : Corner F₀ b₀ u₀) (hw : w ≠ j) (hx : 0 < x j) :
    ∀ᶠ t in F₀, Strand.fence j w (u₀ t) (stretch j w (b₀ t) (u₀ t) x) := by
  refine eventually_all.mpr fun m ↦ eventually_all.mpr fun hm ↦ ?_
  have hl : Tendsto (fun t ↦ stretch j w (b₀ t) (u₀ t) x m) F₀ (𝓝 0) := by
    simp only [stretch_at,ratios,hm,↓reduceIte]
    by_cases hj : m = j
    · simpa only [hj,↓reduceIte,zero_mul] using h.tiny.mul_const (x j)
    simpa only [hj,↓reduceIte,zero_mul] using h.lim.mul_const (x m)
  have hh := hl.const_mul 4
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hx)] with t ht
  rw [stretch_at j w _ _ _ j,ratios,ite_eq_right hw.symm,ite_eq_left rfl,
    mul_comm (4:ℝ),mul_assoc,mul_lt_mul_iff_right₀ (h.small t)]
  exact ht

theorem Corner.barrier (h : Corner F₀ b₀ u₀) (L : Fan p i j w) (hx : ∀ m, 0 < x m) :
    ∀ᶠ t in F₀, Strand.barrier i j w (u₀ t) (stretch j w (b₀ t) (u₀ t) x) := by
  have hl : Tendsto u₀ F₀ (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tiny,Eventually.of_forall h.small⟩
  have ht := size_top.comp hl
  refine (h.fence L.apart.2 (hx j)).and (eventually_all.mpr fun m ↦
    eventually_all.mpr fun hm ↦ ?_)
  have hs := (ht.atTop_mul_const (hx m)).eventually (eventually_ge_atTop (x i))
  have hr := (h.rel.mul_const (x j)).eventually
    (ge_mem_nhds (show 0 * x j < x m by simpa using hx m))
  have ha := h.lim.eventually (ge_mem_nhds (show (0:ℝ) < 2 by norm_num))
  filter_upwards [hs,hr,ha] with t hs hr ha
  change x i ≤ size (u₀ t) * x m at hs
  have he : b₀ t * x m ≤ stretch j w (b₀ t) (u₀ t) x m := by
    rw [stretch_at,ratios,ite_eq_right hm]
    split
    · exact mul_le_mul_of_nonneg_right ha (hx m).le
    exact le_rfl
  rw [stretch_at j w _ _ _ i,stretch_at j w _ _ _ j,ratios,ratios,
    ite_eq_right L.ne,ite_eq_right L.apart.1,ite_eq_right L.apart.2.symm,ite_eq_left rfl]
  rw [div_mul_eq_mul_div,div_le_iff₀ (h.pos t),mul_comm (x m)] at hr
  have hb : 0 ≤ size (u₀ t) := (pos_of_mul_pos_left ((hx i).trans_le hs) (hx m).le).le
  refine ⟨hr.trans he,le_trans ?_ (mul_le_mul_of_nonneg_left he hb)⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (h.pos t).le

end Strand

end Hinge

end Prism
end PMix.Fixed
