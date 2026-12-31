module

public import PCoeff.FabricHits
public import PCoeff.FabricContract
public import PMix.AccessPull
public import PMix.AccessFilled
public import PMix.AccessFloor
public import PMix.AccessVisits

/-! # Bijections, area covariance and test visits -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet (n+1))



variable (F : Turn C D c)
include F


theorem preserve : MeasurePreserving (unwrap C D c) D.area C.area := by
  refine ⟨Route.measurable,?_⟩
  ext E he
  rw [Measure.map_apply Route.measurable he,F.area E he,jac,
    ← ENNReal.ofReal_mul (abs_nonneg _),← abs_mul,inv_inv,inv_mul_cancel₀ F.pos.ne',
    abs_one,ENNReal.ofReal_one,one_mul]

theorem fault_pull (E : Set C.Points) (t : ℝ) :
    unwrap C D c ⁻¹' C.fault E (c⁻¹*t) = D.fault (unwrap C D c ⁻¹' E) t := by
  ext p
  simp only [Sheet.fault,mem_preimage,mem_ofPred_eq,unwrap,F.vertical]

theorem hit_pull (E : Set C.Points) (L : ℝ) (p : D.Points) :
    D.segmentHits p (unwrap C D c ⁻¹' E) L =
      (c⁻¹ * ·) ⁻¹' C.segmentHits (unwrap C D c p) E (c⁻¹ * L) := by
  ext t
  simp only [Sheet.segmentHits,mem_preimage,mem_ofPred_eq,unwrap,F.vertical,mem_Ico,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr F.pos),mul_lt_mul_iff_right₀ (inv_pos.mpr F.pos)]

theorem fault_mass (E : Set C.Points) (hm : MeasurableSet E) (t : ℝ) :
    D.area.real (D.fault (unwrap C D c ⁻¹' E) t) = C.area.real (C.fault E (c⁻¹*t)) := by
  rw [← F.fault_pull]
  exact (F.preserve C D).measureReal_preimage (C.mfault hm _).nullMeasurableSet

theorem hit_mass (E : Set C.Points) (L : ℝ) (p : D.Points) (t : ℝ) :
    volume.real (D.segmentHits p (D.fault (unwrap C D c ⁻¹' E) t) L) =
      c * volume.real (C.segmentHits (unwrap C D c p) (C.fault E (c⁻¹*t)) (c⁻¹*L)) := by
  rw [← F.fault_pull,F.hit_pull,measureReal_def,Real.volume_preimage_mul_left
    (inv_pos.mpr F.pos).ne',inv_inv,abs_of_pos F.pos,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal F.pos.le]
  rfl

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet (n+1))



variable (F : Turn C D c)
include F

theorem filled [IsProbabilityMeasure C.area]
    {δ ε N L a k b : ℝ} (he : 0 < ε) (hr : ∀ i, δ ≤ C.r i) (hb : ∀ i, C.r i ≤ 1)
    (hv : C.Visits N) (hs : 0 ≤ b)
    (hL : c*(N+1) ≤ L) (ha : 4*a ≤ c*(ε*δ)) (hk : 2*k ≤ c*(ε*δ))
    {E : Set C.Points} (hm : MeasurableSet E) (hl : C.Layer E)
    (hd : ∀ t : ℝ, b < t → t < 4*a → 2*ε < C.area.real (C.fault E (c⁻¹*t))) :
    D.Displaced (unwrap C D c ⁻¹' E) L a k b := by
  apply D.displacement
  intro t ht ht' p
  have h₁ : 0 ≤ c⁻¹*t := mul_nonneg (inv_pos.mpr F.pos).le (hs.trans ht.le)
  have h₂ : c⁻¹*t ≤ ε * δ := (inv_mul_le_iff₀ F.pos).mpr (ht'.le.trans ha)
  obtain ⟨i,hi⟩ := C.core_band hm hl hr he h₁ h₂ (hd t ht ht')
  rw [F.hit_mass]
  refine hk.trans (mul_le_mul_of_nonneg_left (hi.le.trans ?_) F.pos.le)
  apply (C.hits_ge hv hb h₁ hl _ i).trans
  exact C.hits_mono _ _ ((le_inv_mul_iff₀ F.pos).mpr hL)

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet (n+1))


variable {l : List (Arrow (Fin (n+1)))}
    {i : Fin (n+1)} {k : ℕ}

theorem enter_old (F : Turn C D c)
    (hl : Walk C.row l D.row) (hw : Widths l C.w (c • D.w))
    (hr : c⁻¹ • D.r = C.r ᵥ* product ℝ l) (p : D.Points) (hp : D.ht p = 0)
    (h : 0 < product ℝ l i (D.label p)) :
    ∃ b ∈ Ico 0 (D.r (D.label p)), C.label (unwrap C D c (D.V.move b p)) = i ∧
      C.ht (unwrap C D c (D.V.move b p)) = 0 := by
  let j := D.label p
  obtain ⟨k,hk,hi⟩ := List.mem_iff_getElem.mp (occurrence h)
  let b := spanLen ((itinerary l j).take k) C.r
  have ha (u) := C.room.pos.trans_le (C.large u)
  have hb : 0 ≤ b := spanLen_nonneg _ ha
  have he := before_end _ ha hk
  have hb' : b < spanLen (itinerary l j) C.r :=
    lt_of_lt_of_le (lt_add_of_pos_right b (ha _)) he
  rw [word_height,← hr,Pi.smul_apply,smul_eq_mul,lt_inv_mul_iff₀ F.pos] at hb'
  have hm : c*b ∈ Ico 0 (D.r j) := ⟨mul_nonneg F.pos.le hb,hb'⟩
  obtain ⟨hu,hv⟩ := D.rise p (c*b) (by rw [hp,zero_add]; exact hm)
  rw [hp,zero_add] at hv
  have hzero : c⁻¹*D.ht (D.V.move (c*b) p) -
      spanLen ((itinerary l (D.label p)).take k) C.r = 0 := by
    rw [hv,inv_mul_cancel_left₀ F.pos.ne']
    exact sub_self b
  obtain ⟨hs,ht⟩ := floor_read C D F.pos hl hw _ hu hk (by
    rw [hzero]; exact ⟨le_rfl,ha _⟩)
  exact ⟨c*b,hm,hs.trans hi,(congrArg Prod.snd ht).trans hzero⟩

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet (n+1))


variable {l : List (Arrow (Fin (n+1)))}
    {i : Fin (n+1)} {k : ℕ}

include D in
theorem visits (F : Turn C D c)
    (hl : Walk C.row l D.row) (hw : Widths l C.w (c • D.w))
    (hr : c⁻¹ • D.r = C.r ᵥ* product ℝ l) (hh : ∀ i j, 0 < product ℝ l i j)
    (hb : ∀ j, D.r j ≤ 1) {b : ℝ} (hc : c⁻¹ ≤ b) : C.Visits (2*b) := by
  intro p i
  obtain ⟨q,rfl⟩ := F.onto p
  obtain ⟨s,hs,hs'⟩ := D.next_base q hb
  obtain ⟨t,ht,ht'⟩ := F.enter_old C D hl hw hr _ hs' (hh i _)
  refine ⟨c⁻¹*(s+t),⟨mul_nonneg (inv_pos.mpr F.pos).le (add_nonneg hs.1 ht.1),?_⟩,?_⟩
  · rw [mul_comm]
    exact mul_le_mul (by linarith [hs.2,ht.2.trans_le (hb _)]) hc
      (inv_pos.mpr F.pos).le (by norm_num)
  rw [← F.vertical,D.V.add]
  exact ht'

end Route
end PMix.Fixed.Fabric
end
