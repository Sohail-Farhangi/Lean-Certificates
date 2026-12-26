module

public import IET.ExtractionMeasurableLie

/-! # Trace and associative envelopes under semilinear change of frame -/

@[expose] public section
noncomputable section
namespace IET.Split

open Filter MeasureTheory Module IET.Extraction

variable {X K A B M : Type*} [MeasurableSpace X] [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M]
    {μ : Measure X} {S : X → X} {J : Regular X K}
    {s : X → K ≃+* K} {σ : K ≃+* K}

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open LinearMap

variable (e : A ≃ₛₗ[(σ : K →+* K)] A)

theorem move_mul (f g : End K A) : move e e (f * g) = move e e f * move e e g := by
  ext v
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [End.mul_apply,move_apply,move_apply,move_apply,End.mul_apply]

theorem move_scalar (r : K) : move e e (algebraMap K (End K A) r) =
    algebraMap K (End K A) (σ r) := by
  ext v
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [move_apply]
  exact e.map_smulₛₗ _ _

theorem move_rankOne [FiniteDimensional K A] (f : A →ₗ[K] K) (v : A) :
    trace K A (move e e (f.smulRight v)) = σ (trace K A (f.smulRight v)) := by
  let g : A →ₗ[K] K := {
    toFun a := σ (f (e.symm a))
    map_add' := by intros; simp
    map_smul' := by
      intro t a
      rw [map_smulₛₗ,map_smul,smul_eq_mul,map_mul]
      change σ (σ.symm t) * _ = t * _
      rw [RingEquiv.apply_symm_apply] }
  have he : move e e (f.smulRight v) = g.smulRight (e v) := by
    ext a
    obtain ⟨w,rfl⟩ := e.surjective a
    rw [move_apply,smulRight_apply,smulRight_apply,e.map_smulₛₗ]
    change σ (f w) • e v = σ (f (e.symm (e w))) • e v
    rw [e.symm_apply_apply]
  rw [he,trace_smulRight,trace_smulRight]
  change σ (f (e.symm (e v))) = _
  rw [e.symm_apply_apply]

theorem move_trace [FiniteDimensional K A] (f : End K A) :
    trace K A (move e e f) = σ (trace K A f) := by
  let b := finBasis K A
  have h : f = ∑ i, (b.coord i).smulRight (f (b i)) := by
    ext x
    simp only [LinearMap.sum_apply,smulRight_apply,Basis.coord_apply]
    simpa only [map_sum,map_smul] using congrArg f (b.sum_repr x).symm
  rw [h,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => move_rankOne e _ _)

theorem move_symm (f : End K A) :
    move (σ := σ.symm) e.symm e.symm (move e e f) = f := by
  ext a
  change e.symm (move e e f (e a)) = f a
  rw [move_apply,e.symm_apply_apply]

theorem move_adjoin {U V : Set (End K A)}
    (h : ∀ d ∈ U, move e e d ∈ V) {a : End K A} (ha : a ∈ Algebra.adjoin K U) :
    move e e a ∈ Algebra.adjoin K V := by
  induction ha using Algebra.adjoin_induction with
  | mem d hd => exact Algebra.subset_adjoin (h d hd)
  | algebraMap r => rw [move_scalar]; exact (Algebra.adjoin K V).algebraMap_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [move_mul]; exact mul_mem ha hb

theorem move_envelope {U V : Set (End K A)}
    (h : ∀ d, move e e d ∈ V ↔ d ∈ U) (a : End K A) :
    move e e a ∈ Algebra.adjoin K V ↔ a ∈ Algebra.adjoin K U := by
  refine ⟨fun ha => ?_, move_adjoin e (fun d => (h d).mpr)⟩
  have hb : ∀ d ∈ V, move (σ := σ.symm) e.symm e.symm d ∈ U := by
    intro d hd
    obtain ⟨b,rfl⟩ := (move e e).surjective d
    rw [move_symm]
    exact (h _).mp hd
  simpa only [move_symm] using move_adjoin (σ := σ.symm) e.symm hb ha

theorem move_radical [FiniteDimensional K A] {U V : Subalgebra K (End K A)}
    (h : ∀ d, move e e d ∈ V ↔ d ∈ U) (a : End K A) :
    move e e a ∈ traceRadical V ↔ a ∈ traceRadical U := by
  constructor
  · intro ha
    refine ⟨(h _).mp ha.1,fun b hb => ?_⟩
    apply σ.injective
    change σ (trace K A (a*b)) = σ 0
    rw [← move_trace e,move_mul,map_zero]
    exact ha.2 _ ((h _).mpr hb)
  · intro ha
    refine ⟨(h _).mpr ha.1,fun b hb => ?_⟩
    obtain ⟨b,rfl⟩ := (move e e).surjective b
    change trace K A (move e e a * move e e b) = 0
    rw [← move_mul,move_trace]
    exact (congrArg σ (ha.2 b ((h _).mp hb))).trans (map_zero _)

end IET.Split
end
