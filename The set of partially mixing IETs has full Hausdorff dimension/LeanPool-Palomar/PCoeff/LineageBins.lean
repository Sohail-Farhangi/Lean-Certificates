module

public import PCoeff.LineageTinted
public import PMix.ScreenBins
public import PMix.ScreenOne
public import PMix.ScreenSum

/-! # A finite cover with bounded total weight -/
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


def lo (N r : ℕ) : ℝ := r/(N:ℝ)
def hi (N r : ℕ) : ℝ := ((r:ℝ)+1)/(N:ℝ)
def which (N : ℕ) (x : ℝ) := ⌊(N:ℝ)*x⌋₊

theorem bin (hN : 0 < N) (hx : 0 ≤ x) :
    x ∈ Ico (lo N r) (hi N r) ↔ which N x = r := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [lo,hi,mem_Ico,div_le_iff₀ hn,lt_div_iff₀ hn,mul_comm x,which,
    Nat.floor_eq_iff (mul_nonneg hn.le hx)]

theorem lo_lim (hx : 0 < x) :
    Tendsto (fun N ↦ lo N (which N x)) atTop (𝓝 x) := by
  simp only [lo,which,div_eq_inv_mul]
  exact lower_tendsto tendsto_natCast_atTop_atTop tendsto_const_nhds hx

theorem hi_lim (hx : 0 < x) :
    Tendsto (fun N ↦ hi N (which N x)) atTop (𝓝 x) := by
  have h := (lo_lim hx).add
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [add_zero] at h
  simpa only [lo,hi,add_div,one_div,Pi.inv_apply] using h

theorem included (hx : 0 < x) :
    ∀ᶠ N in atTop, which N x < N*N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop x)] with N hN
  change x < (N:ℝ) at hN
  rw [which,Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hx.le),Nat.cast_mul]
  exact mul_lt_mul_of_pos_left hN (hx.trans hN)

abbrev Patch (n : ℕ) := (Fin (n+2) × Fin (n+2)) × ℕ

def book (u : U.states ω) (N : ℕ) : Finset (Patch n) :=
  (Finset.univ.product (Finset.range (N*N))).filter fun i ↦ hi N i.2 < u.val.1.2 i.1.1

def weight (u : U.states ω) (N : ℕ) (i : Patch n) :=
  tintLimit u i.1.1 i.1.2 N (lo N i.2) (hi N i.2)

def cover (u : U.states ω) (N : ℕ) (q : Graph) :=
  ∑ i ∈ book u N, weight u N i q

theorem book_mem {i : Patch n} :
    i ∈ book u N ↔ i.2 < N*N ∧ hi N i.2 < u.val.1.2 i.1.1 := by
  simp [book]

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


theorem weight_mask (u : U.states ω) (N : ℕ) (i : Patch n) : Mask (weight u N i) :=
  tinted_mask U measurable_snd _ _ _ _ _ _ _

theorem mcover (u : U.states ω) (N : ℕ) : Measurable (cover u N) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (weight_mask u N i).meas

theorem active {i : Patch n} (h : weight u N i q ≠ 0) :
    q.1.1 ∈ piece U.ch.row.top u.val.1.1 i.1.1 ∧
    q.2.1 ∈ piece U.ch.row.top u.val.1.1 i.1.2 ∧
    q.1.2 ∈ Ico (lo N i.2) (hi N i.2) := by
  by_contra he
  apply h
  simp only [weight,tintLimit,tinted,ite_eq_right he]

include A in
theorem unique {i : Patch n} (hN : 0 < N) (hx : 0 ≤ q.1.2)
    (h₁ : q.1.1 ∈ piece U.ch.row.top u.val.1.1 I)
    (h₂ : q.2.1 ∈ piece U.ch.row.top u.val.1.1 K)
    (h : weight u N i q ≠ 0) : i = ((I,K),which N q.1.2) := by
  obtain ⟨ha,hb,hc⟩ := active h
  have he := U.docket.sound
  exact Prod.ext (Prod.ext
    (piece_unique (A.Frame u).pos ha h₁ (he.2.2 _).1 (he.2.2 _).1)
    (piece_unique (A.Frame u).pos hb h₂ (he.2.2 _).1 (he.2.2 _).1))
    ((bin hN hx).mp hc).symm

include A in
theorem cover_bound (h₁ : q.1 ∈ domain U.ch.row u.val.1.1 u.val.1.2)
    (h₂ : q.2 ∈ domain U.ch.row u.val.1.1 u.val.1.2) (N : ℕ) : |cover u N q| ≤ 1 := by
  rcases N.eq_zero_or_pos with rfl|hN
  · simp [cover,book]
  obtain ⟨I,hI,hx⟩ := h₁
  obtain ⟨K,hK,_⟩ := h₂
  let i : Patch n := ((I,K),which N q.1.2)
  have hz (l : Patch n) (he : l ≠ i) : weight u N l q = 0 :=
    Classical.byContradiction (fun h ↦ he (unique A hN hx.1 hI hK h))
  by_cases hi : i ∈ book u N
  · rw [cover,Finset.sum_eq_single_of_mem i hi (fun l _ ↦ hz l)]
    exact (weight_mask _ _ _).bound _
  rw [cover,Finset.sum_eq_zero (fun l hl ↦ hz l (by rintro rfl; contradiction))]
  simp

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


theorem add_cover (u : U.states ω) (N : ℕ) (L : ProbabilityMeasure Picture)
    (hm : Measurable g) (hg : ∀ p, |g p| ≤ 1)
    (h : ∀ i ∈ book u N, (∫ z, weight u N i z.1 * g z.2 ∂(L : Measure Picture)) = 0) :
    (∫ z, cover u N z.1 * g z.2 ∂(L : Measure Picture)) = 0 := by
  have hi (i : Patch n) : Integrable (fun z : Picture ↦ weight u N i z.1 * g z.2)
      (L : Measure Picture) := by
    refine Integrable.of_bound ((((weight_mask u N i).meas.comp measurable_fst).mul
      (hm.comp measurable_snd)).aestronglyMeasurable) 1 (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans ((weight_mask _ _ _).bound _)
  simp only [cover,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_eq_zero h

theorem sum_zero (v : A.SpectralView A.chain.channels u L b k π)
    (he : a' < A.chain.clock s' i) (hr : a+1 < A.chain.clock s M) (N : ℕ) :
    (∫ z, cover u N z.1 * gapTest ((U.stage ω s').floorSet i a')
      ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) z.2
        ∂(L : Measure Picture)) = 0 := by
  have hm := mgapTest ((U.stage ω s').floor_meas he)
    ((U.stage ω s).floor_meas (Nat.lt_of_succ_lt hr)) ((U.stage ω s).floor_meas hr)
  apply add_cover u N L hm (gap_bound _ _ _)
  intro y hy
  have hh := book_mem.mp hy
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro h
    rw [h,zero_mul] at hh
    exact Nat.not_lt_zero _ hh.1))
  exact A.tinted_zero v he hr (show 0 ≤ lo N y.2 by unfold lo; positivity)
    (show lo N y.2 < hi N y.2 by unfold lo hi; exact div_lt_div_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hN) hh.2 y.1.2 N

end Screen
end Admitted
end PMix.Lineage.Atlas
end
