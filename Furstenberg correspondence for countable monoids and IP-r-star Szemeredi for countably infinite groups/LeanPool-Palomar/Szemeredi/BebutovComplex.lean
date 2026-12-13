module

public import Szemeredi.BebutovMeans

/-! # Complex means and left invariance on the Bebutov C*-algebra -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Szemeredi.Envelope Szemeredi.Amenable
open scoped BoundedContinuousFunction
namespace Szemeredi.Bebutov

variable {G : Type*} [TopologicalSpace G]

abbrev embed := ContinuousLinearMap.compLeftContinuousBounded G Complex.ofRealCLM
abbrev realPart := ContinuousLinearMap.compLeftContinuousBounded G Complex.reCLM
abbrev imagPart := ContinuousLinearMap.compLeftContinuousBounded G Complex.imCLM

/-- Positivity is tested on embedded nonnegative real functions. -/
structure ComplexMean (G : Type*) [TopologicalSpace G] where
  M : (G →ᵇ ℂ) →ₗ[ℂ] ℂ
  normed : M 1 = 1
  positive : ∀ f : G →ᵇ ℝ, (∀ g, 0 ≤ f g) → ∃ r : ℝ, 0 ≤ r ∧ M (embed f) = r

def restrictReal (m : ComplexMean G) : Mean G where
  M := Complex.reCLM.toLinearMap.comp
    ((m.M.restrictScalars ℝ).comp (embed (G := G)).toLinearMap)
  normed := by
    have he : embed (1 : G →ᵇ ℝ) = 1 := by ext x; simp [embed]
    change (m.M (embed 1)).re = 1
    rw [he,m.normed,Complex.one_re]
  mono f g h := by
    obtain ⟨r,hr,he⟩ := m.positive (g-f) (fun x => sub_nonneg.mpr (h x))
    rw [map_sub,map_sub] at he
    change (m.M (embed f)).re ≤ (m.M (embed g)).re
    rw [← sub_nonneg,← Complex.sub_re,he,Complex.ofReal_re]
    exact hr

theorem real_smul (z : ℂ) (f : G →ᵇ ℂ) :
    realPart (z • f) = z.re • realPart f - z.im • imagPart f := by
  ext x
  exact Complex.mul_re _ _

theorem imag_smul (z : ℂ) (f : G →ᵇ ℂ) :
    imagPart (z • f) = z.re • imagPart f + z.im • realPart f := by
  ext x
  exact Complex.mul_im _ _

def complexify (m : Mean G) : ComplexMean G where
  M := {
    toFun f := ⟨m.M (realPart f),m.M (imagPart f)⟩
    map_add' f g := by
      simp only [map_add]
      rfl
    map_smul' z f := by
      simp only [RingHom.id_apply,smul_eq_mul,real_smul,imag_smul,map_sub,map_add,map_smul]
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] }
  normed := by
    have he : realPart (1 : G →ᵇ ℂ) = 1 := by ext; rfl
    have hi : imagPart (1 : G →ᵇ ℂ) = 0 := by ext; rfl
    change Complex.mk (m.M (realPart 1)) (m.M (imagPart 1)) = 1
    rw [he,hi,m.normed,map_zero]
    rfl
  positive f hf := by
    have he : realPart (embed f) = f := by ext; rfl
    have hi : imagPart (embed f) = 0 := by ext; rfl
    refine ⟨m.M f,(map_zero m.M).ge.trans (m.mono 0 f hf),?_⟩
    change Complex.mk (m.M (realPart (embed f))) (m.M (imagPart (embed f))) = _
    rw [he,hi,map_zero]
    rfl

variable [Group G] [DiscreteTopology G] (D : Set G)

theorem embed_mem {f : G →ᵇ ℝ} (hf : f ∈ algebra D ℝ) : embed f ∈ algebra D ℂ := by
  rw [← evaluate_onto] at hf ⊢
  obtain ⟨u,rfl⟩ := hf
  exact ⟨⟨fun x => u x,Complex.continuous_ofReal.comp u.continuous⟩,rfl⟩

theorem parts_mem {f : G →ᵇ ℂ} (hf : f ∈ algebra D ℂ) :
    realPart f ∈ algebra D ℝ ∧ imagPart f ∈ algebra D ℝ := by
  rw [← evaluate_onto] at hf
  rw [← evaluate_onto]
  obtain ⟨u,rfl⟩ := hf
  exact ⟨⟨⟨fun x => (u x).re,Complex.continuous_re.comp u.continuous⟩,rfl⟩,
    ⟨⟨fun x => (u x).im,Complex.continuous_im.comp u.continuous⟩,rfl⟩⟩

def InvariantOnAlgebra (m : ComplexMean G) : Prop :=
  ∀ s, ∀ f ∈ algebra D ℂ, m.M (translate ℂ s f) = m.M f

theorem real_admissible {m : ComplexMean G} (h : InvariantOnAlgebra D m) :
    Admissible D (restrictReal m) := by
  intro s f hf
  exact congrArg Complex.re (h s _ (embed_mem D hf))

theorem complex_admissible {m : Mean G} (h : Admissible D m) :
    InvariantOnAlgebra D (complexify m) := by
  intro s f hf
  obtain ⟨hr,hi⟩ := parts_mem D hf
  exact Complex.ext (h s _ hr) (h s _ hi)

/-- Exactly the mean values from the original nonparadoxical-density definition. -/
def meanValues : Set ℝ :=
  {r | ∃ m : ComplexMean G, InvariantOnAlgebra D m ∧ m.M (embed (ind D)) = r}

def nonparadoxical : ℝ := sSup (insert 0 (meanValues D))

variable [Countable G]

theorem meanValues_eq : meanValues D = npValues D := by
  ext r
  constructor
  · rintro ⟨m,hm,he⟩
    have hr := value_of_mean D _ (real_admissible D hm)
    change (m.M (embed (ind D))).re ∈ npValues D at hr
    rwa [he,Complex.ofReal_re] at hr
  intro h
  obtain ⟨m,hm,rfl⟩ := mean_of_value D h
  refine ⟨complexify m,complex_admissible D hm,?_⟩
  have he : realPart (embed (ind D)) = ind D := by ext; rfl
  have hi : imagPart (embed (ind D)) = 0 := by ext; rfl
  change Complex.mk (m.M (realPart (embed (ind D)))) (m.M (imagPart (embed (ind D)))) = _
  rw [he,hi,map_zero]
  rfl

theorem nonparadoxical_eq : nonparadoxical D = dnp D := by
  rw [nonparadoxical,meanValues_eq,dnp]

end Szemeredi.Bebutov
