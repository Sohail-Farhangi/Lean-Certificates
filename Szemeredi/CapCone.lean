module

public import Szemeredi.CapSlices
public import Szemeredi.CapDense

/-! # Normalized spherical measure via radial projection of the solid ball -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal
namespace Szemeredi.Cap

attribute [local instance] planeHaar vecHaar

def closedSolid : PositiveCompacts Vec where
  carrier := {p | sqN p ≤ 1}
  isCompact' := isCompact_Icc.of_isClosed_subset
    (isClosed_le sqN_cont continuous_const) (fun _ h => box h)
  interior_nonempty' := by
    have hs : solid ⊆ {p | sqN p ≤ 1} := fun p h => (show sqN p < 1 from h).le
    exact ⟨0,interior_maximal hs solid_open (show (0 : Vec) ∈ solid by norm_num [solid,sqN])⟩

/-- A linear isometry for the Euclidean quadratic form preserves volume.
Normalize uniqueness of Haar measure on the same closed ball. -/
theorem volume_preserved (T : Lin) (ht : ∀ p, sqN (T p) = sqN p) :
    MeasurePreserving T volume volume := by
  have hm := T.continuous.measurable
  have hs : T ⁻¹' (closedSolid : Set Vec) = (closedSolid : Set Vec) := by
    ext p
    change sqN (T p) ≤ 1 ↔ sqN p ≤ 1
    rw [ht]
  refine ⟨hm,?_⟩
  have he := addHaarMeasure_unique ((volume : Measure Vec).map T) closedSolid
  rw [Measure.map_apply hm closedSolid.isCompact.measurableSet,hs] at he
  exact he.trans (addHaarMeasure_unique volume closedSolid).symm

theorem off_plane : ∀ᵐ p : Vec, p.1 ≠ 0 := by
  have hs : {p : Vec | p.1 = 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set Plane) := by
    ext p
    simp
  simp only [ae_iff,ne_eq,not_not]
  rw [hs,volume_eq_prod,prod_prod,Real.volume_singleton,zero_mul]

theorem rad_positive : ∀ᵐ p : Vec, 0 < rad p := by
  filter_upwards [off_plane] with p hp
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (add_nonneg
    (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero hp))

theorem upper_half : volume.real solid = volume.real upper + volume.real upper := by
  let V := (rot 0 Real.pi) ⁻¹' upper
  have hv : MeasurableSet V := upper_meas.preimage (rot 0 Real.pi).continuous.measurable
  have hv' : V ⊆ solid := fun p h => by
    have ht : sqN (rot 0 Real.pi p) < 1 := upper_sub h
    rw [rot_sqN] at ht
    exact ht
  have he (p : Vec) : p ∈ V ↔ p.1 < 0 ∧ sqN p < 1 := by
    change ( (rot 0 Real.pi p).1 > 0 ∧ sqN (rot 0 Real.pi p) < 1 ) ↔ _
    rw [rot_sqN]
    change (0 < (spin 0 Real.pi p).1 ∧ sqN p < 1) ↔ _
    simp [spin]
  have hd : Disjoint upper V :=
    Set.disjoint_left.mpr (fun p hu hl => hu.1.asymm ((he p).mp hl).1)
  have hs : solid =ᵐ[volume] upper ∪ V := by
    filter_upwards [off_plane] with p hp
    apply propext
    change p ∈ solid ↔ p ∈ upper ∨ p ∈ V
    rw [he]
    exact ⟨fun h => (lt_or_gt_of_ne hp).elim (fun h' => Or.inr ⟨h',h⟩)
      (fun h' => Or.inl ⟨h',h⟩),fun h => h.elim And.right And.right⟩
  rw [measureReal_congr hs,measureReal_union hd hv (finite_sub upper_sub) (finite_sub hv')]
  exact congrArg (volume.real upper + ·)
    ((volume_preserved _ (rot_sqN 0 Real.pi)).measureReal_preimage upper_meas.nullMeasurableSet)

def ballLaw : Measure Vec := (volume solid)⁻¹ • volume.restrict solid

instance ballLaw_prob : IsProbabilityMeasure ballLaw := by
  constructor
  rw [ballLaw,Measure.smul_apply,restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel solid_pos.ne' solid_finite]

theorem ball_preserved (T : Lin) (ht : ∀ p, sqN (T p) = sqN p) :
    MeasurePreserving T ballLaw ballLaw := by
  have hs : T ⁻¹' solid = solid := by ext p; simp [solid,ht]
  have h := (volume_preserved T ht).restrict_preimage solid_open.measurableSet
  rw [hs] at h
  exact h.smul_measure _

theorem sqN_smul (a : ℝ) (p : Vec) : sqN (a • p) = a^2 * sqN p := by
  simp [sqN]
  ring

def directionVec (p : Vec) : Vec :=
  if rad p = 0 then north.val else (rad p)⁻¹ • p

def dir (p : Vec) : S := ⟨directionVec p,by
  unfold directionVec
  split
  · exact north.property
  · next h =>
    rw [sqN_smul,inv_pow,← rad_sq,inv_mul_cancel₀ (pow_ne_zero _ h)]⟩

theorem dir_meas : Measurable dir := by
  have hd : Measurable directionVec :=
    Measurable.ite (isClosed_eq rad_cont continuous_const).measurableSet
      measurable_const (rad_cont.measurable.inv.smul measurable_id)
  exact hd.subtype_mk

theorem dir_height {p : Vec} (h : 0 < rad p) : height (dir p) = p.1 / rad p := by
  change (directionVec p).1 = _
  simp [directionVec,h.ne',div_eq_inv_mul]

def sigma : Measure S := ballLaw.map dir

instance sigma_prob : IsProbabilityMeasure sigma := by
  constructor
  rw [sigma,Measure.map_apply dir_meas MeasurableSet.univ,Set.preimage_univ,measure_univ]

/-- All Euclidean orthogonal transformations preserve the direction law. -/
theorem sigma_preserved (T : Lin) (ht : ∀ p, sqN (T p) = sqN p)
    (V : S → S) (hv : ∀ p, (V p).val = T p.val) :
    MeasurePreserving V sigma sigma := by
  have hm : Measurable V := by
    have hv' : Measurable (fun p : S => (V p).val) := by
      simp_rw [hv]
      exact T.continuous.measurable.comp measurable_subtype_coe
    exact hv'.subtype_mk
  have hr : ∀ᵐ p ∂ballLaw, 0 < rad p := ae_smul_measure (ae_restrict_of_ae rad_positive) _
  have he : V ∘ dir =ᵐ[ballLaw] dir ∘ T := by
    filter_upwards [hr] with p hp
    apply Subtype.ext
    rw [Function.comp_apply,Function.comp_apply,hv]
    have he' : rad (T p) = rad p := congrArg Real.sqrt (ht p)
    change T (directionVec p) = directionVec (T p)
    simp [directionVec,he',hp.ne']
  refine ⟨hm,?_⟩
  unfold sigma
  rw [Measure.map_map hm dir_meas,Measure.map_congr he,
    ← Measure.map_map dir_meas T.continuous.measurable,(ball_preserved T ht).map_eq]

theorem act_preserved (g : F) : MeasurePreserving (act g) sigma sigma :=
  sigma_preserved (rho g) (rho_sqN g) (act g) (fun _ => rfl)

theorem turn_preserved (i : Fin 2) (t : ℝ) : MeasurePreserving (turn i t) sigma sigma :=
  sigma_preserved (rot i t) (rot_sqN i t) (turn i t) (fun _ => rfl)

end Szemeredi.Cap
