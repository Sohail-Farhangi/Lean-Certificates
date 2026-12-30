module

public import Sharp.FiniteLaw
public import Sharp.Extension
public import Sharp.Recurrence

/-! # Realizing arbitrary real positive-definite covariances -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix

namespace Sharp

variable {G : Type} [AddGroup G]

def covMat {I : Type} (c : G → ℝ) (v : I → G) : Matrix I I ℝ :=
  Matrix.of fun i j => c (v i - v j)

@[simp] theorem covMat_apply {I : Type} (c : G → ℝ) (v : I → G) (i j : I) :
    covMat c v i j = c (v i - v j) := rfl

/-- Normalized even positive-definite function. All finite index lists are tested. -/
structure Covariance (c : G → ℝ) : Prop where
  norm : c 0 = 1
  even : ∀ g, c (-g) = c g
  psd : ∀ {I : Type} [Fintype I] (v : I → G), (covMat c v).PosSemidef

def Joint (c : G → ℝ) (μ : Measure (G → ℝ)) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (v : I → G),
    MeasurePreserving (fun (x : G → ℝ) i => x (v i)) μ
      (normalLaw (covMat c v) : Measure (I → ℝ))

variable {c : G → ℝ} {μ : Measure (G → ℝ)}

def finiteFamily (c : G → ℝ) (I : Finset G) : ProbabilityMeasure (I → ℝ) := by
  classical
  exact normalLaw (covMat c (fun i : I => (i:G)))

theorem Covariance.realize [Countable G] (hc : Covariance c) :
    ∃ ν : ProbabilityMeasure (G → ℝ), Joint c ν := by
  classical
  have h (I : Finset G) : ∃ ν : ProbabilityMeasure (G → ℝ),
      (∀ g, (ν : Measure (G → ℝ)).map (fun x => x g) = gaussianReal 0 1) ∧
      ∀ J ⊆ I, ν.map (J.restrict (π := fun _ => ℝ)) = finiteFamily c J := by
    let K := insert (0:G) I
    let f : G → K := fun g => if h : g ∈ K then ⟨g,h⟩ else ⟨0,Finset.mem_insert_self ..⟩
    let v : K → G := Subtype.val
    let L := normalLaw (covMat c v)
    let e := fun (x : K → ℝ) (g : G) => x (f g)
    have hme : Measurable e := Measurable.of_eval fun g => measurable_pi_apply (f g)
    refine ⟨L.map e,fun g => ?_,fun J hj => ?_⟩
    · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply _) hme]
      have h' := (eval_law (hc.psd v) (f g)).map_eq
      simp only [covMat_apply, sub_self, hc.norm, Real.toNNReal_one] at h'
      exact h'
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map (Finset.measurable_restrict _) hme]
      let w := fun j : J => f j
      have hw : (covMat c v).submatrix w w = covMat c (fun j : J => (j:G)) := by
        have he (j : J) : v (w j) = j := by
          have : (j:G) ∈ K := Finset.mem_insert_of_mem (hj j.2)
          simp [v,w,f,this]
        ext i j
        simp only [Matrix.submatrix_apply, covMat_apply, he]
      have h' := (select_law (hc.psd v) w).map_eq
      rw [hw] at h'
      exact h'
  obtain ⟨ν,hν⟩ := extend_marginals _ _ h
  refine ⟨ν,?_⟩
  intro I i di v
  let J := Finset.univ.image v
  let f := fun i => (⟨v i,Finset.mem_image_of_mem v (Finset.mem_univ i)⟩ : J)
  have hJ : MeasurePreserving (J.restrict (π := fun _ => ℝ)) (ν : Measure (G → ℝ))
      (finiteFamily c J : Measure (J → ℝ)) :=
    ⟨J.measurable_restrict,congrArg (fun P : ProbabilityMeasure (J → ℝ) => P.toMeasure) (hν J)⟩
  exact (select_law (hc.psd (fun j : J => (j:G))) f).comp hJ

end Sharp
