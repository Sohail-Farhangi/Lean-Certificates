module

public import PMix.OffsetBands
public import PMix.OffsetRetain

/-! # Vertical laws of retained pieces, with the multiplicity factor -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace PMix.Offset.Bands

variable {P : Constants} {S r b w : ℝ} {C : Column P S r} (H : Bands C)
  {X : Type*} [MeasurableSpace X] {u : X → ℝ} {ν m : Measure X} {F : Set X}

theorem band_push (hs : 0 < S) (hu : Measurable u) (hw : 0 ≤ w)
    (hmap : ν.map u = ENNReal.ofReal w • volume.restrict (window r b))
    {i : Fin P.d} {j : ℕ} (hj : j ∈ H.keys i) :
    (ν.restrict (H.band u b i j)).map (H.level u b i) =
      ENNReal.ofReal (w/S) • volume.restrict (window (C.height i) (S*b)) := by
  apply Eq.trans _ (localHeight_push hs (H.low i j hj) (H.high i j hj) hu hw hmap)
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (H.band_measurable hu b i j)] with x hx
  exact H.level_eq hj hx

theorem pooled_push (hs : 0 < S) (hu : Measurable u) (hw : 0 ≤ w)
    (hmap : ν.map u = ENNReal.ofReal w • volume.restrict (window r b))
    (i : Fin P.d) :
    (ν.restrict (H.pooled u b i)).map (H.level u b i) =
      ENNReal.ofReal (w * (C.N i / S)) • volume.restrict (window (C.height i) (S*b)) := by
  ext Z hZ
  let V := H.level u b i ⁻¹' Z
  have hm : MeasurableSet V := hZ.preimage (H.level_measurable hu b i)
  let T := volume.restrict (window (C.height i) (S*b))
  have hj : ∀ j ∈ H.keys i, ν (V ∩ H.band u b i j) = ENNReal.ofReal (w/S) * T Z := by
    intro j h
    have h' := congrArg (fun α : Measure ℝ ↦ α Z) (H.band_push hs hu hw hmap h)
    change ((ν.restrict (H.band u b i j)).map (H.level u b i)) Z =
      (ENNReal.ofReal (w/S) • T) Z at h'
    rwa [Measure.map_apply (H.level_measurable hu b i) hZ,Measure.restrict_apply hm,
      Measure.smul_apply,smul_eq_mul] at h'
  have hdis : PairwiseDisjoint (↑(H.keys i)) (fun j ↦ V ∩ H.band u b i j) := by
    intro j ha l hb h
    exact (H.disjoint u b i ha hb h).mono inter_subset_right inter_subset_right
  rw [Measure.map_apply (H.level_measurable hu b i) hZ,Measure.restrict_apply hm,
    Measure.smul_apply,smul_eq_mul]
  change ν (V ∩ ⋃ j ∈ H.keys i, H.band u b i j) = _ * T Z
  simp only [inter_iUnion]
  rw [measure_biUnion_finset hdis (fun j _ ↦ hm.inter (H.band_measurable hu b i j)),
    Finset.sum_congr rfl hj, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, H.count]
  congr 1
  rw [show w * (((H.keys i).card : ℝ) / S) = ((H.keys i).card : ℝ) * (w/S) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

def pieces (hs : 0 < S) (hu : Measurable u) (hw : 0 ≤ w)
    (hmap : (m.restrict F).map u = ENNReal.ofReal w • volume.restrict (window r b)) :
    Pieces C (S*b) w m F where
  part i := (m.restrict F).restrict (H.pooled u b i)
  cover := H.pooled_cover _ hu b
  coord := H.level u b
  measurable := H.level_measurable hu b
  uniform := H.pooled_push hs hu hw hmap

end PMix.Offset.Bands
