module

public import IET.SplitObject

/-! # Changing the right-hand frame carries along the chart -/

@[expose] public section
noncomputable section
namespace IET.Split.Frames.Generic

open Matrix
variable {ι κ K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Generic ι κ K E} {σ : K ≃+* K} {τ : E ≃+* E}
  {T : Matrix ι κ K → Matrix ι κ K}

local notation "γ" => algebraMap K E

structure Right (G : Generic ι κ K E) (σ : K ≃+* K) (τ : E ≃+* E)
    (T : Matrix ι κ K → Matrix ι κ K) : Prop where
  base : ∀ c, τ (γ c) = γ (σ c)
  onto : Function.Surjective T
  twist : ∀ v, (G.twist v).map τ = G.twist (T v)

theorem right_exists (G : Generic ι κ K E) (σ : K ≃+* K)
    (U : Matrix ι ι K) (V : Matrix κ κ K) (hu : IsUnit U.det) (hv : IsUnit V.det) :
    ∃ τ : E ≃+* E, G.Right σ τ (fun v => U * v.map σ * V⁻¹) := by
  obtain ⟨τ,hb,ha,hb'⟩ := G.move σ 1 1 U V (by simp) (by simp) hu hv
  refine ⟨τ,hb,?_,?_⟩
  · intro w
    refine ⟨(U⁻¹ * w * V).map σ.symm,?_⟩
    have e : ((U⁻¹ * w * V).map σ.symm).map σ = U⁻¹ * w * V :=
      Matrix.ext fun _ _ => σ.apply_symm_apply _
    dsimp only
    rw [e,← Matrix.mul_assoc,U.mul_nonsing_inv_cancel_left _ hu,
      V.mul_nonsing_inv_cancel_right _ hv]
  · intro v
    have he : (v.map γ).map τ = (v.map σ).map γ := Matrix.ext fun _ _ => hb _
    have hi : (G.b⁻¹).map τ = (G.b.map τ)⁻¹ := inv_map τ.toRingHom _ G.hb
    simp only [Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul] at ha hb'
    unfold twist
    rw [Matrix.map_mul,Matrix.map_mul,he,hi,ha,hb',Matrix.mul_inv_rev,
      Matrix.map_mul,Matrix.map_mul,inv_map _ V hv]
    simp only [Matrix.mul_assoc]

namespace Right

theorem sub (h : G.Right σ τ T) (v w) : T (v-w) = T v - T w := by
  apply G.injective
  rw [← h.twist,G.twist_sub,map_minus,h.twist,h.twist,G.twist_sub]

theorem smul (h : G.Right σ τ T) (c : K) (v) : T (c • v) = σ c • T v := by
  apply G.injective
  rw [← h.twist,G.twist_smul,G.twist_smul,← h.twist]
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,h.base]

variable {W V : Submodule K (Matrix ι κ K)} {p q : Matrix ι κ K}

theorem direction (h : G.Right σ τ T) (he : ∀ v, v - p ∈ W ↔ T v - q ∈ V)
    (v : Matrix ι κ K) : T v ∈ V ↔ v ∈ W := by
  have hp : T p - q ∈ V := (he _).mp (by rw [sub_self]; exact zero_mem _)
  have ht : T (v+p) - q = T v + (T p - q) := by
    have hz := h.sub (v+p) p
    rw [add_sub_cancel_right] at hz
    rw [sub_eq_iff_eq_add.mp hz.symm,add_sub_assoc]
  have h' := he (v+p)
  rw [add_sub_cancel_right,ht] at h'
  rw [h']
  exact ⟨fun hv => V.add_mem hv hp,fun hv => by
    simpa only [add_sub_cancel_right] using V.sub_mem hv hp⟩

omit [Algebra K E] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem map_span (τ : E ≃+* E) (s : Set (Matrix ι κ E)) (Z : Submodule E (Matrix ι κ E))
    (h : ∀ z ∈ s, z.map τ ∈ Z) : ∀ z ∈ Submodule.span E s, z.map τ ∈ Z := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => rw [Matrix.map_zero _ (map_zero _)]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.map_add _ (map_add _)]; exact Z.add_mem hx hy
  | smul c x _ hx =>
    have he : (c • x).map τ = τ c • x.map τ := Matrix.ext fun _ _ => map_mul τ _ _
    rw [he]
    exact Z.smul_mem _ hx

theorem chart (h : G.Right σ τ T) (he : ∀ v, v - p ∈ W ↔ T v - q ∈ V)
    (z : Matrix ι κ E) : z.map τ ∈ G.chart V ↔ z ∈ G.chart W := by
  constructor
  · intro hz
    have hi : (z.map τ).map τ.symm = z := Matrix.ext fun _ _ => τ.symm_apply_apply _
    rw [← hi]
    apply map_span τ.symm _ _ _ _ hz
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,rfl⟩ := h.onto w
    rw [← h.twist,show ((G.twist v).map τ).map τ.symm = G.twist v from
      Matrix.ext fun _ _ => τ.symm_apply_apply _]
    exact G.mem_chart ((h.direction he _).mp hw)
  · apply map_span τ _ _
    rintro _ ⟨v,hv,rfl⟩
    rw [h.twist]
    exact G.mem_chart ((h.direction he _).mpr hv)

end Right
end IET.Split.Frames.Generic
end
