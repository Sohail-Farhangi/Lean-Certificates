module

public import IET.Spectral
public import IET.HierarchyGram
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Spectral moments and the Hilbert space of phases

The phase monomials are total and their translations act isometrically.
Convergence at each lattice index suffices for convergence of every
Gram entry of a finite list of orbit vectors.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy
open scoped Topology InnerProductSpace

variable {G Δ : Type*} [AddCommGroup G] [AddCommGroup Δ]

/-- Spectral moments converge to the moments of a phase law on the
quotient specified by π. -/
def HasMoments (σ : Measure Frequency) (h : ℕ → G →+ ℤ)
    (π : G →+ Δ) (ν : Measure (Phase Δ)) : Prop :=
  ∀ a, Tendsto (fun n => spectralFourier σ (.ofAdd (h n a)))
    atTop (𝓝 (∫ χ, wave (π a) χ ∂ν))

variable (ν : Measure (Phase Δ)) [IsFiniteMeasure ν]

def phaseVec (a : Δ) : Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ (wave a)

theorem phaseVec_ae (a : Δ) : phaseVec ν a =ᵐ[ν] wave a :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (wave a)

theorem phaseVec_inner (a b : Δ) :
    ⟪phaseVec ν a, phaseVec ν b⟫_ℂ = ∫ χ, wave (b - a) χ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [phaseVec_ae ν a, phaseVec_ae ν b] with χ ha hb
  rw [ha,hb,sub_eq_add_neg,wave_add,wave_neg]
  rfl

theorem phaseVec_dense [Countable Δ] (π : G →+ Δ) (hp : Function.Surjective π) :
    Dense (Submodule.span ℂ (Set.range (fun a => phaseVec ν (π a))) : Set (Lp ℂ 2 ν)) := by
  let _ : Countable (Multiplicative Δ) := Multiplicative.ofAdd.surjective.countable
  have hd := (ContinuousMap.toLp_denseRange (p := 2) ℂ ν ℂ (by simp)).comp
    (denseRange_dualCharacterSpan (G := Multiplicative Δ)).denseRange_val
    (ContinuousMap.toLp 2 ν ℂ).continuous
  apply hd.mono
  rintro _ ⟨⟨f,hf⟩,rfl⟩
  change ContinuousMap.toLp 2 ν ℂ f ∈ Submodule.span ℂ _
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v,rfl⟩ := hf
    obtain ⟨a,ha⟩ := hp v.toAdd
    exact Submodule.subset_span ⟨a, by change phaseVec ν (π a) = _; rw [ha]; rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

omit [IsFiniteMeasure ν] in
theorem shift_mem (a : Δ) (p : Lp ℂ 2 ν) :
    MemLp (fun χ => wave a χ * p χ) 2 ν := by
  refine (Lp.memLp p).mono ((wave a).continuous.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable p)) ?_
  exact .of_forall fun χ => by simp [wave_unit]

def shiftFn (a : Δ) (p : Lp ℂ 2 ν) : Lp ℂ 2 ν := (shift_mem ν a p).toLp _

omit [IsFiniteMeasure ν] in
theorem shiftFn_ae (a : Δ) (p : Lp ℂ 2 ν) :
    ∀ᵐ χ ∂ν, shiftFn ν a p χ = wave a χ * p χ := MemLp.coeFn_toLp _

def phaseShift (a : Δ) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν where
  toFun := shiftFn ν a
  map_add' p q := by
    apply Lp.ext
    filter_upwards [shiftFn_ae ν a (p+q), Lp.coeFn_add p q,
      Lp.coeFn_add (shiftFn ν a p) (shiftFn ν a q), shiftFn_ae ν a p, shiftFn_ae ν a q]
      with χ h hpq hsum hp hq
    rw [h,hpq,hsum,Pi.add_apply,Pi.add_apply,hp,hq,mul_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [shiftFn_ae ν a (c • p), Lp.coeFn_smul c p,
      Lp.coeFn_smul c (shiftFn ν a p), shiftFn_ae ν a p] with χ h hcp hsum hp
    simp only [h,hcp,hsum,Pi.smul_apply,hp,RingHom.id_apply,mul_smul_comm]
  norm_map' p := by
    have he : ∀ᵐ χ ∂ν, ‖shiftFn ν a p χ‖ = ‖p χ‖ := by
      filter_upwards [shiftFn_ae ν a p] with χ h
      rw [h,norm_mul,wave_unit,one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

omit [IsFiniteMeasure ν] in
theorem phaseShift_ae (a : Δ) (p : Lp ℂ 2 ν) :
    ∀ᵐ χ ∂ν, phaseShift ν a p χ = wave a χ * p χ := shiftFn_ae ν a p

theorem phaseShift_apply (a b : Δ) :
    phaseShift ν a (phaseVec ν b) = phaseVec ν (a+b) := by
  apply Lp.ext
  filter_upwards [phaseShift_ae ν a (phaseVec ν b), phaseVec_ae ν b,
    phaseVec_ae ν (a+b)] with χ he hb hab
  rw [he, hb, hab, wave_add]

variable {ν} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem gram_limit (U : H ≃ₗᵢ[ℂ] H) (f : H) {h : ℕ → G →+ ℤ} {π : G →+ Δ}
    (hM : HasMoments (dualVectorSpectralMeasure (action U) f) h π ν) (a b : G) :
    Tendsto (fun n => ⟪action U (.ofAdd (h n a)) f, action U (.ofAdd (h n b)) f⟫_ℂ)
      atTop (𝓝 ⟪phaseVec ν (π a), phaseVec ν (π b)⟫_ℂ) := by
  rw [phaseVec_inner, ← map_sub]
  apply (hM (b - a)).congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [spectralFourier_dualVectorSpectralMeasure, map_sub]
  rw [← (action U (.ofAdd (h n a))).inner_map_map f]
  congr 1
  change (action U (.ofAdd (h n a)) * action U (.ofAdd (h n b - h n a))) f = _
  rw [← map_mul, ← ofAdd_add, add_sub_cancel]

end IET.Clock

end
