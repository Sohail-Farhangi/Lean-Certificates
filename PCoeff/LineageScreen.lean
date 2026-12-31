module

public import PCoeff.LineageBins
public import PMix.ScreenShade
public import PMix.ScreenFull
public import PMix.ScreenLimit

/-! # Removing the cutoffs in the cover -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Lineage.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}

namespace Screen
variable {x : ℝ}


theorem full_shade {d : Plane} (hx : 0 < x) (hd : d ≠ 0)
    (hl : 0 < x + d.2) (hh : x + d.2 < H) :
    ∀ᶠ N in atTop, shade N (lo N (which N x)) (hi N (which N x)) H d = 1 := by
  have hp : 0 < clearance x x H d :=
    lt_min (norm_pos_iff.mpr hd) (lt_min hl (sub_pos.mpr hh))
  have hc : Tendsto (fun N ↦ clearance (lo N (which N x)) (hi N (which N x)) H d)
      atTop (𝓝 (clearance x x H d)) := by
    unfold clearance
    exact tendsto_const_nhds.min (((lo_lim hx).add_const _).min
      (tendsto_const_nhds.sub ((hi_lim hx).add_const _)))
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt hc hp] with N hN h
  apply min_eq_left
  rw [← div_le_iff₀' (Nat.cast_pos.mpr hN : (0:ℝ) < N),one_div]
  exact h.le.trans (le_max_right _ _)

end Screen
end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Lineage.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}

namespace Screen
variable {x : ℝ}


def apartWeight (q : Graph) : ℝ := if q.1 ≠ q.2 then 1 else 0

theorem mapartWeight : Measurable apartWeight :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd).compl
    measurable_const measurable_const

include A in
theorem cover_full (h₁ : q.1 ∈ domain U.ch.row u.val.1.1 u.val.1.2)
    (h₂ : q.2 ∈ domain U.ch.row u.val.1.1 u.val.1.2)
    (hx : 0 < q.1.2) (hy : 0 < q.2.2) :
    ∀ᶠ N in atTop, cover u N q = apartWeight q := by
  by_cases hq : q.1 = q.2
  · refine .of_forall fun N ↦ ?_
    rw [apartWeight,ite_eq_right (not_not.mpr hq),cover]
    exact Finset.sum_eq_zero fun i _ ↦ tinted_diag U _ _ _ _ _ _ _ _ hq
  obtain ⟨I,hI,hI'⟩ := h₁
  obtain ⟨K,hK,hK'⟩ := h₂
  have he : q.1.2 + (displacement q).2 = q.2.2 := add_sub_cancel _ _
  have hd : displacement q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hs := full_shade (H := u.val.1.2 K) hx hd (by rw [he]; exact hy)
    (by rw [he]; exact hK'.2)
  filter_upwards [eventually_gt_atTop 0,included hx,(hi_lim hx).eventually (gt_mem_nhds hI'.2),
    hs] with N hN hl hr hn
  let i : Patch n := ((I,K),which N q.1.2)
  have hm : i ∈ book u N := book_mem.mpr ⟨hl,hr⟩
  have hz (l : Patch n) (_ : l ∈ book u N) (he : l ≠ i) : weight u N l q = 0 :=
    Classical.byContradiction (fun h ↦ he (unique A hN hx.le hI hK h))
  rw [cover,Finset.sum_eq_single_of_mem i hm hz,apartWeight,ite_eq_left hq]
  have ht : q.1.2 ∈ Ico (lo N i.2) (hi N i.2) := (bin hN hx.le).mpr rfl
  exact (ite_eq_left (show _ ∧ _ ∧ _ from ⟨hI,hK,ht⟩)).trans hn

end Screen
end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Lineage.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

namespace Screen
variable {g : Plane → ℝ}


include A in
theorem passage (h : Both u (L.map Prod.fst))
    (hm : Measurable g) (hg : ∀ p, |g p| ≤ 1) :
    Tendsto (fun N ↦ ∫ z, cover u N z.1 * g z.2 ∂(L : Measure Picture))
      atTop (𝓝 (∫ z, apartWeight z.1 * g z.2 ∂(L : Measure Picture))) := by
  have hf : MeasurePreserving Prod.fst (L : Measure Picture) (L.map Prod.fst : Measure Graph) :=
    ⟨measurable_fst,rfl⟩
  have hl := (h.fst.comp hf).quasiMeasurePreserving.ae (A.inside_chart u)
  have hr := (h.snd.comp hf).quasiMeasurePreserving.ae (A.inside_chart u)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    (fun N ↦ (((mcover u N).comp measurable_fst).mul
      (hm.comp measurable_snd)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro N
    filter_upwards [hl,hr] with z hz hw
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans
      (cover_bound A (q := z.1) hz.1 hw.1 N)
  filter_upwards [hl,hr] with z hz hw
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [cover_full A (q := z.1) hz.1 hw.1 hz.2.1 hw.2.1] with N hN
  rw [hN]

theorem apart_zero (v : A.SpectralView A.chain.channels u L b k π)
    (he : a' < A.chain.clock s' i) (hr : a+1 < A.chain.clock s M) :
    (∫ z, apartWeight z.1 * gapTest ((U.stage ω s').floorSet i a')
      ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) z.2
        ∂(L : Measure Picture)) = 0 := by
  have hm := mgapTest ((U.stage ω s').floor_meas he)
    ((U.stage ω s).floor_meas (Nat.lt_of_succ_lt hr)) ((U.stage ω s).floor_meas hr)
  have h := passage A (A.both v.state (A.picture_limit v.law)) hm (gap_bound _ _ _)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (.of_forall fun N ↦ (sum_zero A v he hr N).symm))

end Screen
end Admitted
end PMix.Lineage.Atlas
end
