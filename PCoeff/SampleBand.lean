module

public import PCoeff.Spread

/-! # The integer test need only hold at a single realization -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}

variable {X : Type} (W : ℝ → Window (Gaps r A J) X) {b B t' : ℝ} {j₀ : ℕ}

variable {D u β R h : ℝ}


def SampleBand :=
  ∃ D b : ℝ, 1 ≤ D ∧ 0 < b ∧ ∃ j₀ : ℕ, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j ≥ j₀,
    ∀ (c : Block r A J 1) (w v : Block r A J j),
      w ∈ fibre (recut ((W u).bad j)) c v →
      Sample r u c w v (Pressure.budget D (roof 1 c)) (exp (-b*j))

include C M hs hc in
theorem integral_of_sample (h : SampleBand W) : IntegralBand W := by
  obtain ⟨D,b,hD,hb,j₀,h⟩ := h
  let P := forwardPlane C M
  let Q := reversePlane C M hs hc
  let B := 1 + (k:ℝ)^2*(P.D+Q.D)
  have hB : 1 ≤ B :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (add_nonneg P.bound Q.bound))
  let β := min b (min P.a Q.a) / 2
  have he : β * 2 = min b (min P.a Q.a) := div_mul_cancel₀ _ (by norm_num)
  refine ⟨D*B,β,one_le_mul_of_one_le_of_one_le hD hB,
    div_pos (lt_min hb (lt_min P.positive Q.positive)) (by norm_num),j₀,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u hu hp j hj c w v hw
  have hr : 0 ≤ roof 1 c := (mul_nonneg (Nat.cast_nonneg _) C.log_pos.le).trans (C.linear c)
  have hq := he.trans_le (min_le_right _ _)
  exact spread C hs hp (zero_le_one.trans (budget_one hD hr)) (hu j hj c w v hw)
    (rate_le (he.trans_le (min_le_left _ _)) _) le_rfl hB
    (fun _ hx _ hy ↦ diam_rate P (hq.trans (min_le_left _ _)) v hx hy)
    (fun _ hx _ hy ↦ diam_rate Q (hq.trans (min_le_right _ _)) w hx hy)
    (budget_factor hD hB hr)

include C M hs hc in
theorem thin_of_sample (h : SampleBand W)
    (hw : ∀ n w, ∀ᶠ u in 𝓝[>] (0:ℝ), w ∈ (W u).safe n) :
    (gauge C M).Thin W :=
  catalogue_thin C M hs hc W (list_of_integral C M hs W (integral_of_sample C M hs hc W h)) hw

end Return

end PMix.Fixed
