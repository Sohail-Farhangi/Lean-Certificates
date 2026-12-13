module

public import Szemeredi.WalkWeights
public import Szemeredi.WAP

/-! # Positive extension of a state from a dense orbit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Szemeredi.Amenable
open scoped BoundedContinuousFunction
namespace Szemeredi.Bebutov

variable {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [CompactSpace Y]

structure State (Y : Type*) [TopologicalSpace Y] where
  L : C(Y,ℝ) →ₗ[ℝ] ℝ
  normed : L 1 = 1
  mono : ∀ f g, (∀ x, f x ≤ g x) → L f ≤ L g

omit [CompactSpace Y] in
theorem State.constant (s : State Y) (c : ℝ) : s.L (c • (1 : C(Y,ℝ))) = c := by
  rw [map_smul,smul_eq_mul,s.normed,mul_one]

def State.cone (s : State Y) (i : G → Y) : PointedCone ℝ (G →ᵇ ℝ) where
  carrier := {v | ∃ f : C(Y,ℝ), s.L f = 0 ∧ ∀ x, f (i x) ≤ v x}
  zero_mem' := ⟨0,map_zero _,fun _ => le_rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨f+g,by rw [map_add,hf,hg,add_zero],fun x => add_le_add (hu x) (hv x)⟩
  smul_mem' := by
    rintro ⟨r,hr⟩ u ⟨f,hf,hu⟩
    exact ⟨r • f,by rw [map_smul,hf,smul_zero],fun x => mul_le_mul_of_nonneg_left (hu x) hr⟩

omit [CompactSpace Y] in
theorem State.extension (s : State Y) (i : G → Y) (hi : DenseRange i) :
    ∃ m : Mean G, ∀ (f : C(Y,ℝ)) (v : G →ᵇ ℝ), (∀ g, v g = f (i g)) → m.M v = s.L f := by
  let e := (BoundedContinuousFunction.evalCLM ℝ (1:G) (β := ℝ)).toLinearMap.toPMap
    (Walk.constants G)
  have hpos : ∀ v : e.domain, (v : G →ᵇ ℝ) ∈ s.cone i → 0 ≤ e v := by
    rintro v ⟨f,hf,hv⟩
    have hc : ∀ x, v.val x = v.val 1 := v.prop
    have h (y : Y) : f y ≤ v.val 1 :=
      hi.induction_on y (p := fun z => f z ≤ v.val 1)
        (isClosed_le f.continuous continuous_const) fun g => (hv g).trans_eq (hc g)
    have hle := s.mono f (v.val 1 • 1) (fun y => by simpa using h y)
    rw [hf,s.constant] at hle
    exact hle
  have hd : ∀ y : G →ᵇ ℝ, ∃ v : e.domain, (v : G →ᵇ ℝ) + y ∈ s.cone i := by
    intro y
    refine ⟨⟨BoundedContinuousFunction.const G ‖y‖,fun _ => rfl⟩,0,map_zero _,fun x => ?_⟩
    change 0 ≤ ‖y‖ + y x
    have h : |y x| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using y.norm_coe_le_norm x
    linarith [(abs_le.mp h).1]
  obtain ⟨M,he,hM⟩ := riesz_extension (s.cone i) e hpos hd
  have hm : M 1 = 1 := he ⟨1,fun _ => rfl⟩
  have hmono : ∀ f g : G →ᵇ ℝ, (∀ x, f x ≤ g x) → M f ≤ M g := by
    intro f g h
    have hh : g-f ∈ s.cone i := ⟨0,map_zero _,fun x => sub_nonneg.mpr (h x)⟩
    exact sub_nonneg.mp ((map_sub M g f) ▸ hM _ hh)
  refine ⟨⟨M,hm,hmono⟩,fun f v hv => ?_⟩
  let V := v - s.L f • (1 : G →ᵇ ℝ)
  have hh : ∀ a : ℝ, a • V ∈ s.cone i := by
    intro a
    refine ⟨a • (f - s.L f • 1),by rw [map_smul,map_sub,s.constant,sub_self,smul_zero],fun x => ?_⟩
    change a * (f (i x) - s.L f * 1) ≤ a * (v x - s.L f * 1)
    rw [hv]
  have hn := hM _ (hh (-1))
  have hp := hM _ (hh 1)
  rw [map_smul,smul_eq_mul,neg_one_mul] at hn
  rw [one_smul] at hp
  have hz : M V = 0 := le_antisymm (neg_nonneg.mp hn) hp
  simpa only [V,map_sub,map_smul,smul_eq_mul,hm,mul_one,sub_eq_zero] using hz

def State.integrate [MeasurableSpace Y] [BorelSpace Y] (μ : ProbabilityMeasure Y) : State Y where
  L := {
    toFun f := ∫ x, f x ∂(μ : Measure Y)
    map_add' f g := integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' c f := integral_const_mul c _ }
  normed := by simp
  mono f g h := integral_mono
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h

end Szemeredi.Bebutov
