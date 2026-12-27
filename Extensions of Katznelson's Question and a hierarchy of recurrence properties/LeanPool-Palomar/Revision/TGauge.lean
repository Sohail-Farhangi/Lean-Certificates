module
public import Revision.TDense
public import Revision.TToken

/-! Base-dependent changes of coordinates preserve all central fiber translations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ} {u : Base → Fiber n}

def gauge (hu : Continuous u) : Motion (X n) :=
  (⟨⟨fun x => (x.1,u x.1*x.2),fun x => (x.1,(u x.1)⁻¹*x.2),
    fun x => by simp,fun x => by simp⟩,
  continuous_fst.prodMk ((hu.comp continuous_fst).mul continuous_snd),
  continuous_fst.prodMk ((hu.comp continuous_fst).inv.mul continuous_snd)⟩ : X n ≃ₜ X n)

@[simp] theorem gauge_apply (hu : Continuous u) (x : X n) :
    (gauge hu).home x = (x.1,u x.1*x.2) := rfl

theorem gauge_tri (hu : Continuous u) : Tri (gauge hu) 0 := by
  refine ⟨by simp,fun i x y h => ?_⟩
  simp [h.1,mul_assoc]

theorem gauge_fixed (hu : Continuous u) (j : Item n) :
    tilt (gauge hu) (J j.1 j.2) = J j.1 j.2 := by
  apply mul_inv_eq_of_eq_mul
  apply eq_of_home
  intro x
  simp only [prod_home,gauge_apply,J,L_apply,← mul_assoc,key_ctr j.1 j.2 (u x.1)]

theorem tilt_at (τ v : Motion (X n)) (x : X n) :
    (tilt τ v).home (τ.home x) = τ.home (v.home x) := by simp [tilt]

theorem trial {V : Set (Motion (X n))} {g : Motion (X n)} (hv : V ∈ 𝓝 g) :
    ∃ ε > (0:ℝ), ∀ τ f : Motion (X n),
      (∀ x, dist (τ.home (f.home x)) (g.home (τ.home x)) < ε) → tilt τ f ∈ V := by
  obtain ⟨ε,he,h⟩ := control hv
  refine ⟨ε,he,fun τ f ha => h _ ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := τ.home.surjective y
  rw [tilt_at]
  exact ha x

theorem multiple {A B : Type} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
    [Mul B] [ContinuousMul B] {f : A → B} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x y, dist x y < δ → ∀ z, dist (f x * z) (f y * z) < ε := by
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous
      (show Continuous (fun a : A × B => f a.1 * a.2) from
      (hf.comp continuous_fst).mul continuous_snd)) ε he
  exact ⟨δ,hd,fun x y hxy z => h (a := (x,z)) (b := (y,z)) (by simp [Prod.dist_eq,hxy])⟩

end Katznelson.Stack
end
