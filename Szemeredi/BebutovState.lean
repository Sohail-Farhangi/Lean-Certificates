module

public import Szemeredi.BebutovEnvelope

/-! # Extension of every state of the Bebutov algebra to an ambient mean -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Szemeredi.Envelope Szemeredi.Amenable
open scoped BoundedContinuousFunction
namespace Szemeredi.Bebutov

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] (D : Set G)

def onto : C(exactOrbit D,ℂ) →ₗ[ℂ] algebra D ℂ where
  toFun f := ⟨evaluate D ℂ f,by rw [← evaluate_onto]; exact ⟨f,rfl⟩⟩
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' c f := Subtype.ext (map_smul _ _ _)

theorem onto_surj : Function.Surjective (onto D) := by
  rintro ⟨v,h⟩
  rw [← evaluate_onto] at h
  obtain ⟨f,rfl⟩ := h
  exact ⟨f,rfl⟩

structure AlgebraState where
  L : ↥(algebra D ℂ) →ₗ[ℂ] ℂ
  normed : L 1 = 1
  positive : ∀ f : algebra D ℂ, (∀ g, 0 ≤ (f.val g).re ∧ (f.val g).im = 0) →
    ∃ r : ℝ, 0 ≤ r ∧ L f = r

abbrev embC {Y : Type*} [TopologicalSpace Y] :=
  ContinuousLinearMap.compLeftContinuous ℝ Y Complex.ofRealCLM

variable {D} (s : AlgebraState D)

def AlgebraState.real : State (exactOrbit D) where
  L := Complex.reCLM.toLinearMap.comp
    (((s.L.comp (onto D)).restrictScalars ℝ).comp embC.toLinearMap)
  normed := by
    have he : onto D (embC 1) = 1 := by
      apply Subtype.ext
      ext g
      simp [onto,embC]
    change (s.L (onto D (embC 1))).re = 1
    rw [he,s.normed,Complex.one_re]
  mono f g h := by
    have hh (x) : 0 ≤ ((onto D (embC (g-f))).val x).re ∧
        ((onto D (embC (g-f))).val x).im = 0 :=
      ⟨sub_nonneg.mpr (h (name D x)),rfl⟩
    obtain ⟨r,hr,he⟩ := s.positive _ hh
    rw [map_sub,map_sub,map_sub] at he
    change (s.L (onto D (embC f))).re ≤ (s.L (onto D (embC g))).re
    rw [← sub_nonneg,← Complex.sub_re,he,Complex.ofReal_re]
    exact hr

theorem AlgebraState.imag_zero (f : C(exactOrbit D,ℝ)) :
    (s.L (onto D (embC f))).im = 0 := by
  let c : C(exactOrbit D,ℝ) := ‖f‖ • 1
  have hc (x) : c x = ‖f‖ := by simp [c]
  have hp (u : C(exactOrbit D,ℝ)) (hu : ∀ x, 0 ≤ u x) :
      (s.L (onto D (embC u))).im = 0 := by
    obtain ⟨r,_,he⟩ := s.positive (onto D (embC u)) (fun g => ⟨hu (name D g),rfl⟩)
    rw [he,Complex.ofReal_im]
  have h₁ := hp c (fun x => by rw [hc]; exact norm_nonneg _)
  have h₂ := hp (f+c) (fun x => by
    rw [ContinuousMap.add_apply,hc]
    have h : |f x| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
    linarith [(abs_le.mp h).1])
  rwa [map_add,map_add,map_add,Complex.add_im,h₁,add_zero] at h₂

theorem AlgebraState.extension :
    ∃ m : ComplexMean G, ∀ f : algebra D ℂ, m.M f.val = s.L f := by
  obtain ⟨m,hm⟩ := s.real.extension (name D) (dense_name D)
  let μ := complexify m
  have h (f : C(exactOrbit D,ℝ)) :
      μ.M (onto D (embC f)).val = s.L (onto D (embC f)) := by
    have he : realPart (onto D (embC f)).val = evaluate D ℝ f := by ext; rfl
    have hi : imagPart (onto D (embC f)).val = 0 := by ext; rfl
    apply Complex.ext
    · change m.M (realPart (onto D (embC f)).val) = _
      rw [he]
      exact hm f _ (fun _ => rfl)
    change m.M (imagPart (onto D (embC f)).val) = _
    rw [hi,map_zero,s.imag_zero]
  refine ⟨μ,fun f => ?_⟩
  obtain ⟨u,rfl⟩ := onto_surj D f
  let r : C(exactOrbit D,ℝ) := ⟨fun x => (u x).re,Complex.continuous_re.comp u.continuous⟩
  let i : C(exactOrbit D,ℝ) := ⟨fun x => (u x).im,Complex.continuous_im.comp u.continuous⟩
  have he : u = embC r + Complex.I • embC i := by
    ext x
    change u x = (↑(u x).re : ℂ) + Complex.I * ↑(u x).im
    rw [mul_comm,Complex.re_add_im]
  rw [he,map_add,map_smul,map_add,map_smul]
  change μ.M ((onto D (embC r)).val + Complex.I • (onto D (embC i)).val) = _
  rw [map_add,map_smul,h,h]

end Szemeredi.Bebutov
