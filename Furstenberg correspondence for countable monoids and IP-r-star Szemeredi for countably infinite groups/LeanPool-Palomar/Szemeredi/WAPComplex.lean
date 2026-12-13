module
public import Szemeredi.WAPGroup
public import Szemeredi.BebutovComplex

/-! # Complex-valued weakly almost periodic functions -/

@[expose] public section
noncomputable section
open Set Szemeredi.Bebutov
open scoped BoundedContinuousFunction
namespace Szemeredi.Amenable.ComplexWAP

variable {S : Type*} [TopologicalSpace S]

abbrev WR (S : Type*) [TopologicalSpace S] := WeakSpace ℝ (S →ᵇ ℝ)
abbrev WC (S : Type*) [TopologicalSpace S] := WeakSpace ℂ (S →ᵇ ℂ)

theorem complex_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hr : Continuous fun x => (f x).re) (hi : Continuous fun x => (f x).im) : Continuous f :=
  ((Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul continuous_const)).congr
      (fun x => Complex.re_add_im (f x))

def extend (L : (S →ᵇ ℝ) →L[ℝ] ℝ) : (S →ᵇ ℂ) →L[ℂ] ℂ where
  toFun f := ⟨L (Bebutov.realPart f),L (imagPart f)⟩
  map_add' f g := by simp only [map_add]; rfl
  map_smul' z f := by
    simp only [RingHom.id_apply,smul_eq_mul,real_smul,imag_smul,map_sub,map_add,map_smul]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  cont := complex_cont (L.continuous.comp Bebutov.realPart.continuous) (L.continuous.comp imagPart.continuous)

theorem real_cont : Continuous (fun x : WC S => weak (Bebutov.realPart (unweak x))) := by
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ (S →ᵇ ℝ)).flip
  intro L
  exact Complex.continuous_re.comp (weak_eval (extend L))

theorem imag_cont : Continuous (fun x : WC S => weak (imagPart (unweak x))) := by
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ (S →ᵇ ℝ)).flip
  intro L
  exact Complex.continuous_im.comp (weak_eval (extend L))

theorem embed_cont : Continuous (fun x : WR S => weak (embed (unweak x))) := by
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℂ (S →ᵇ ℂ)).flip
  intro L
  let T := (L.restrictScalars ℝ).comp (embed (G := S))
  exact complex_cont (weak_eval (Complex.reCLM.comp T)) (weak_eval (Complex.imCLM.comp T))

def combine (z : WR S × WR S) : WC S :=
  weak (embed (unweak z.1) + Complex.I • embed (unweak z.2))

theorem combine_cont : Continuous (combine (S := S)) := by
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℂ (S →ᵇ ℂ)).flip
  intro L
  have he : Continuous fun x : WR S => L (embed (unweak x)) := (weak_eval L).comp embed_cont
  change Continuous fun z : WR S × WR S =>
    L (embed (unweak z.1) + Complex.I • embed (unweak z.2))
  simp_rw [map_add,map_smul,smul_eq_mul]
  exact (he.comp continuous_fst).add (continuous_const.mul (he.comp continuous_snd))

theorem split (f : S →ᵇ ℂ) : embed (Bebutov.realPart f) + Complex.I • embed (imagPart f) = f := by
  ext s
  change ↑(f s).re + Complex.I * ↑(f s).im = f s
  rw [mul_comm,Complex.re_add_im]

set_option maxHeartbeats 1000000 in
theorem compact_iff {I : Type*} {v : I → S →ᵇ ℂ} :
    RelWeakCompact v ↔ RelWeakCompact (fun i => Bebutov.realPart (v i)) ∧
      RelWeakCompact (fun i => imagPart (v i)) := by
  have := weak_t2 (𝕜 := ℝ) (S := S)
  have := weak_t2 (𝕜 := ℂ) (S := S)
  constructor
  · intro h
    constructor
    · have hr := IsCompact.image h real_cont
      refine hr.of_isClosed_subset isClosed_closure (closure_minimal ?_ hr.isClosed)
      rintro _ ⟨i,rfl⟩
      exact ⟨_,subset_closure (mem_range_self i),rfl⟩
    · have hi := IsCompact.image h imag_cont
      refine hi.of_isClosed_subset isClosed_closure (closure_minimal ?_ hi.isClosed)
      rintro _ ⟨i,rfl⟩
      exact ⟨_,subset_closure (mem_range_self i),rfl⟩
  · rintro ⟨hr,hi⟩
    have hh := (IsCompact.prod hr hi).image combine_cont
    refine hh.of_isClosed_subset isClosed_closure (closure_minimal ?_ hh.isClosed)
    rintro _ ⟨i,rfl⟩
    exact ⟨(weak (Bebutov.realPart (v i)),weak (imagPart (v i))),⟨subset_closure (mem_range_self i),subset_closure (mem_range_self i)⟩,
      congrArg weak (split (v i))⟩

variable [Monoid S] [DiscreteTopology S]

def right (a : S) (f : S →ᵇ ℂ) : S →ᵇ ℂ :=
  f.compContinuous ⟨fun t => t*a,continuous_of_discreteTopology⟩

def left (a : S) (f : S →ᵇ ℂ) : S →ᵇ ℂ :=
  f.compContinuous ⟨fun t => a*t,continuous_of_discreteTopology⟩

def Weak (f : S →ᵇ ℂ) := RelWeakCompact (fun t => right t f)
def WeakLeft (f : S →ᵇ ℂ) := RelWeakCompact (fun t => left t f)

variable [Countable S] {f g : S →ᵇ ℂ}

theorem parts : Weak f ↔ WAP (Bebutov.realPart f) ∧ WAP (imagPart f) := by
  rw [← weak_iff_double,← weak_iff_double]
  exact compact_iff (v := fun t => right t f)

theorem weak_iff_left : Weak f ↔ WeakLeft f := by
  rw [parts,← weak_iff_double,← weak_iff_double,Amenable.weak_iff_left,Amenable.weak_iff_left]
  exact (compact_iff (v := fun t => left t f)).symm

theorem Weak.left (hf : Weak f) (s : S) : Weak (ComplexWAP.left s f) :=
  parts.mpr ⟨(parts.mp hf).1.left s,(parts.mp hf).2.left s⟩

theorem Weak.right (hf : Weak f) (s : S) : Weak (ComplexWAP.right s f) :=
  parts.mpr ⟨(parts.mp hf).1.right s,(parts.mp hf).2.right s⟩

theorem Weak.add (hf : Weak f) (hg : Weak g) : Weak (f+g) := by
  rw [parts,map_add,map_add]
  exact ⟨(parts.mp hf).1.add (parts.mp hg).1,(parts.mp hf).2.add (parts.mp hg).2⟩

theorem Weak.mul (hf : Weak f) (hg : Weak g) : Weak (f*g) := by
  obtain ⟨hr,hi⟩ := parts.mp hf
  obtain ⟨kr,ki⟩ := parts.mp hg
  have hre : Bebutov.realPart (f*g) = Bebutov.realPart f * Bebutov.realPart g - imagPart f * imagPart g := by
    ext x
    exact Complex.mul_re _ _
  have him : imagPart (f*g) = Bebutov.realPart f * imagPart g + imagPart f * Bebutov.realPart g := by
    ext x
    exact Complex.mul_im _ _
  rw [parts,hre,him]
  exact ⟨(wapAlgebra S).sub_mem (hr.mul kr) (hi.mul ki),(hr.mul ki).add (hi.mul kr)⟩

theorem Weak.star (hf : Weak f) : Weak (Star.star f) := by
  obtain ⟨hr,hi⟩ := parts.mp hf
  have hre : Bebutov.realPart (Star.star f) = Bebutov.realPart f := by ext x; rfl
  have him : imagPart (Star.star f) = -imagPart f := by ext x; rfl
  rw [parts,hre,him]
  exact ⟨hr,(wapAlgebra S).neg_mem hi⟩

theorem constant (z : ℂ) : Weak (BoundedContinuousFunction.const S z) :=
  parts.mpr ⟨wap_const z.re,wap_const z.im⟩

def algebra (S : Type*) [Monoid S] [TopologicalSpace S] [DiscreteTopology S]
    [Countable S] : StarSubalgebra ℂ (S →ᵇ ℂ) where
  carrier := {f | Weak f}
  mul_mem' := Weak.mul
  add_mem' := Weak.add
  algebraMap_mem' z := by
    have he : algebraMap ℂ (S →ᵇ ℂ) z = BoundedContinuousFunction.const S z := by
      ext
      simp
    rw [he]
    exact constant z
  zero_mem' := constant 0
  one_mem' := constant 1
  star_mem' := Weak.star

set_option maxHeartbeats 650000 in
theorem closed : IsClosed (algebra S : Set (S →ᵇ ℂ)) := by
  have he : (algebra S : Set (S →ᵇ ℂ)) =
      (Bebutov.realPart ⁻¹' {u | WAP u}) ∩ (imagPart ⁻¹' {u | WAP u}) :=
    Set.ext fun _ => parts
  rw [he]
  exact (closed_wap.preimage Bebutov.realPart.continuous).inter (closed_wap.preimage imagPart.continuous)

theorem embedded {u : S →ᵇ ℝ} : Weak (embed u) ↔ WeakWAP u := by
  have hre : Bebutov.realPart (embed u) = u := by ext; rfl
  have him : imagPart (embed u) = 0 := by ext; rfl
  rw [parts,hre,him,weak_iff_double]
  exact ⟨And.left,fun h => ⟨h,wap_const 0⟩⟩

end Szemeredi.Amenable.ComplexWAP
