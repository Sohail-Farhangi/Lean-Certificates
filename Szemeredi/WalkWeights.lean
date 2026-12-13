module

public import Szemeredi.WalkMean
public import Szemeredi.Amenable

/-! # Full-support random walks and stationary means on all bounded functions -/
@[expose] public section
noncomputable section
open Set Szemeredi.Amenable
open scoped BoundedContinuousFunction
namespace Szemeredi.Walk

structure Weight (G : Type*) where
  w : G → ℝ
  pos : ∀ h, 0 < w h
  sum : HasSum w 1

theorem weight_exists (G : Type*) [Nonempty G] [Countable G] : Nonempty (Weight G) := by
  let _ := Encodable.ofCountable G
  let f := fun g : G => (1/2 : ℝ)^Encodable.encode g
  have hf (g) : 0 < f g := by unfold f; positivity
  have hs : Summable f :=
    (summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)).comp_injective
      Encodable.encode_injective
  have hp := hs.tsum_pos (fun g => (hf g).le) (Classical.arbitrary G) (hf _)
  refine ⟨fun g => f g / ∑' h, f h,fun g => div_pos (hf g) hp,?_⟩
  have h := (hs.div_const (∑' h, f h)).hasSum
  rwa [tsum_div_const,div_self hp.ne'] at h

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] (p : Weight G)

/-- Equation (3.1), with the series required to converge to the specified mean. -/
def StationaryFor (m : Mean G) : Prop :=
  ∀ f, HasSum (fun h => p.w h * m.M (left h f)) (m.M f)

theorem weighted_summable (f : G →ᵇ ℝ) :
    Summable (fun h => p.w h • left h f) := by
  apply Summable.of_norm_bounded (p.sum.summable.mul_right ‖f‖)
  intro h
  rw [norm_smul,Real.norm_of_nonneg (p.pos h).le]
  exact mul_le_mul_of_nonneg_left (f.norm_compContinuous_le _) (p.pos h).le

def average : (G →ᵇ ℝ) →ₗ[ℝ] (G →ᵇ ℝ) where
  toFun f := ∑' h, p.w h • left h f
  map_add' f g := by
    simp only [map_add,smul_add]
    exact (weighted_summable p f).tsum_add (weighted_summable p g)
  map_smul' r f := by
    simp only [map_smul,RingHom.id_apply,smul_comm (p.w _) r]
    exact (weighted_summable p f).tsum_const_smul r

theorem average_apply (f : G →ᵇ ℝ) (g : G) :
    HasSum (fun h => p.w h * f (h*g)) (average p f g) :=
  (weighted_summable p f).hasSum.mapL (BoundedContinuousFunction.evalCLM ℝ g)

theorem average_le (f : G →ᵇ ℝ) (g : G) {M : ℝ} (hb : ∀ x, f x ≤ M) :
    average p f g ≤ M := by
  have hs := average_apply p f g
  have hm := p.sum.mul_right M
  simpa only [hs.tsum_eq,hm.tsum_eq,one_mul] using hs.summable.tsum_le_tsum
    (fun h => mul_le_mul_of_nonneg_left (hb _) (p.pos h).le) hm.summable

def positiveCone : PointedCone ℝ (G →ᵇ ℝ) where
  carrier := {v | ∃ f, ∀ x, f x - average p f x ≤ v x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u v ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f+g,fun x => ?_⟩
    rw [map_add,add_apply,add_apply,add_apply]
    linarith [hf x,hg x]
  smul_mem' := by
    rintro ⟨r,hr⟩ u ⟨f,hf⟩
    refine ⟨r • f,fun x => ?_⟩
    simp only [map_smul,smul_apply,smul_eq_mul,← mul_sub]
    exact mul_le_mul_of_nonneg_left (hf x) hr

def constants (G : Type*) [Group G] [TopologicalSpace G] : Submodule ℝ (G →ᵇ ℝ) where
  carrier := {f | ∀ x, f x = f 1}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy g; exact congrArg₂ (· + ·) (hx g) (hy g)
  smul_mem' := by intro c x hx g; exact congrArg (fun t : ℝ => c*t) (hx g)

/-- Every full-support probability weight admits a stationary mean. We separate
the constants from the negative cone modulo the coboundaries of the walk. -/
theorem stationaryFor_exists : ∃ m : Mean G, StationaryFor p m := by
  let e := (BoundedContinuousFunction.evalCLM ℝ (1:G) (β := ℝ)).toLinearMap.toPMap (constants G)
  have hpos : ∀ v : e.domain, (v : G →ᵇ ℝ) ∈ positiveCone p → 0 ≤ e v := by
    rintro v ⟨f,hf⟩
    have hv : ∀ x, v.val x = v.val 1 := v.prop
    change 0 ≤ v.val 1
    let b := sSup (range f)
    have hbd : BddAbove (range f) := by
      refine ⟨‖f‖,?_⟩
      rintro _ ⟨x,rfl⟩
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    have hb : b ≤ b + v.val 1 := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨x,rfl⟩
      have h := average_le p f x (M := b) (fun y => le_csSup hbd (mem_range_self y))
      linarith [hf x,hv x]
    linarith
  have hd : ∀ y : G →ᵇ ℝ, ∃ v : e.domain, (v : G →ᵇ ℝ) + y ∈ positiveCone p := by
    intro y
    refine ⟨⟨BoundedContinuousFunction.const G ‖y‖,fun _ => rfl⟩,0,fun x => ?_⟩
    rw [map_zero]
    change (0:ℝ) - 0 ≤ ‖y‖ + y x
    have h : |y x| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using y.norm_coe_le_norm x
    linarith [(abs_le.mp h).1]
  obtain ⟨M,he,hM⟩ := riesz_extension (positiveCone p) e hpos hd
  have hmono : ∀ f g : G →ᵇ ℝ, (∀ x, f x ≤ g x) → M f ≤ M g := by
    intro f g h
    have hh : g-f ∈ positiveCone p := by
      refine ⟨0,fun x => ?_⟩
      rw [map_zero]
      change (0:ℝ) - 0 ≤ g x - f x
      rw [sub_zero]
      exact sub_nonneg.mpr (h x)
    exact sub_nonneg.mp ((map_sub M g f) ▸ hM _ hh)
  let m : Mean G := ⟨M,he ⟨1,fun _ => rfl⟩,hmono⟩
  let L := M.mkContinuous 1 (fun f => by rw [one_mul,Real.norm_eq_abs]; exact m.bound f)
  refine ⟨m,fun f => ?_⟩
  have heq : M (average p f) = M f := by
    have h₁ := hM (f - average p f) ⟨f,fun _ => le_rfl⟩
    have h₂ := hM (-f - average p (-f)) ⟨-f,fun _ => le_rfl⟩
    simp only [map_sub,map_neg] at h₁ h₂
    exact le_antisymm (by linarith) (by linarith)
  have hs := (weighted_summable p f).hasSum.mapL L
  simp only [map_smul,smul_eq_mul] at hs
  change HasSum (fun h => p.w h * M (left h f)) (M f)
  rw [← heq]
  exact hs

end Szemeredi.Walk
