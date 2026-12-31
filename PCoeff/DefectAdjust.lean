module

public import PCoeff.DefectCorners
public import PCoeff.DefectDifference
public import PCoeff.DefectRemove

/-! # A quantitative recentering on a calibrated section -/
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


variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ}

namespace Room
theorem adjust (hc : Calibrated Z hm T) (h : Room m x z d g)
    (hs : Separated p (height p z))
    (hk : 0 ≤ K) (hK : T ≤ K) (hK' : 1 ≤ K*T)
    (hM : K*k ≤ M) (hM' : 2*K/d ≤ M) (hne : Nearby W d M t)
    (s : ℝ) : ∃ u v : ℝ, |u| ≤ d ∧ |v| ≤ d ∧
      error W u (t-v) ≤ error W s t ∧
      |u| ≤ M * error W s t ∧ |v| ≤ M * (2*error W s t) := by
  have hg : d ≤ 4*g := by linarith only [h.good,h.small]
  have hr (i : Fin k) : d ≤ height p z i := by rw [height_roof]; exact hg.trans (h.tall _)
  have hM₀ := (mul_nonneg hk (Nat.cast_nonneg _)).trans hM
  let F := hc.frame h.pos h.wide hr hk hK hK' hM
    ((div_le_div_of_nonneg_right (by linarith only [hk] : K ≤ 2*K) h.pos.le).trans hM')
  obtain ⟨ha,hb⟩ := m.axis.mid m.hr
  let S := hc.seam hK h.pos h.wide hr (m.fore x Z.widths) hs
    (hg.trans (h.high _ ha).1) (hg.trans (h.deep _ hb)) (h.right _ hb)
  obtain ⟨u,v,hu,hv,hl⟩ := hne
  have ht := remove_auxiliary (s:=s) F S h.pos hk hM' hu hv hl
  refine ⟨u,v,hu,hv,ht,?_,?_⟩
  · exact (S.short_h h.pos hk hu (t-v)).trans (mul_le_mul hM' ht measureReal_nonneg hM₀)
  have h' := short_difference W s t u v
  exact (S.short_v h.pos hk hv (s-u)).trans
    (mul_le_mul hM' (by linarith only [ht,h']) measureReal_nonneg hM₀)

end Room

end Defect

end PMix.Fixed
