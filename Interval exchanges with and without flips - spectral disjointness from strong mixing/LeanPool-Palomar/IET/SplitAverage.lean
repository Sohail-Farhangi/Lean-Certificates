module

public import IET.SplitTranslate

/-! # Descent by normalized trace

Taking the trace of the transformed vector over the affine chart field
produces a rational covariant. Pulling it back by the universal frame
gives translation-invariant entries, hence scalars in the initial field.
-/

@[expose] public section
noncomputable section
namespace IET.Split

variable {E : Type*} [Field E]

namespace Frames.Generic
open Matrix
variable {ι κ K : Type*} [Field K] [Algebra K E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Generic ι κ K E} {τ : E ≃+* E} {A : Matrix ι ι K} {B : Matrix κ κ K}
local notation "γ" => algebraMap K E

theorem Left.back_fix (h : G.Left τ A B) (z : Matrix ι κ E)
    (hz : z.map τ = both A B⁻¹ z) : (G.back z).map τ = G.back z := by
  have hi : (G.a⁻¹).map τ = (G.a.map τ)⁻¹ := inv_map τ.toRingHom _ G.ha
  have hu : IsUnit (A.map γ).det := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact h.ha.map _
  change z.map τ = A.map γ * z * (B⁻¹).map γ at hz
  unfold back
  rw [Matrix.map_mul,Matrix.map_mul,hi,h.a,h.b,hz,Matrix.mul_inv_rev,
    Matrix.mul_assoc (A.map γ),Matrix.mul_assoc G.a⁻¹,
    (A.map γ).nonsing_inv_mul_cancel_left _ hu]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((B⁻¹).map γ),← Matrix.map_mul,B.nonsing_inv_mul h.hb,
    Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul]

theorem Left.restrict [CharZero K] (h : G.Left τ A B)
    (W : Submodule K (Matrix ι κ K)) (p : Matrix ι κ K)
    (Q : Module.End E (Matrix ι κ E)) (hq : Chart (G.chart W) Q) :
    ∃ σ : G.ground Q p ≃+* G.ground Q p,
      ∀ c : G.ground Q p, τ c = σ c := by
  exact ⟨{
    toFun := fun c => ⟨τ c, h.ground_mem W Q hq p _ c.property⟩
    invFun := fun c => ⟨τ.symm c,h.symm.ground_mem W Q hq p _ c.property⟩
    left_inv := fun _ => Subtype.ext (τ.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (τ.apply_symm_apply _)
    map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _)
    map_add' := fun _ _ => Subtype.ext (map_add τ _ _) },fun _ => rfl⟩

variable (G)

theorem descend [CharZero K] [CharZero E]
    (W : Submodule K (Matrix ι κ K)) (p v : Matrix ι κ K)
    (hvp : v - p ∈ W) (hv : Infinitesimal W p v) (Q : Module.End E (Matrix ι κ E))
    (hq : Chart (G.chart W) Q) :
    ∃ w : Matrix ι κ K, w - p ∈ W ∧ ∀ i j, G.twist w i j ∈ G.ground Q p := by
  let L := G.ground Q p
  obtain ⟨P,hp,hf,he⟩ := average_exists L E
  let z := (G.twist v).map P
  have hτ (τ : E ≃+* E) (A : Matrix ι ι K) (B : Matrix κ κ K)
      (h : G.Left τ A B) : (G.back z).map τ = G.back z := by
    apply h.back_fix
    obtain ⟨σ,hσ⟩ := h.restrict W p Q hq
    unfold z
    rw [← both_comm, ← h.twist_map]
    ext i k
    exact (he σ τ hσ _ (G.algebraic W p v hv Q hq i k)).symm
  have hw (i : ι) (k : κ) : ∃ c : K, γ c = G.back z i k := by
    apply G.fixed
    intro τ A B hA hB hK ha hb
    exact congrArg (fun t => t i k) (hτ τ A B ⟨hA,hB,hK,ha,hb⟩)
  choose w hw using hw
  let r := Matrix.of w
  have heq : r.map γ = G.back z := Matrix.ext hw
  have hr : G.twist r = z := by
    unfold twist
    rw [heq,back,← Matrix.mul_assoc G.a,G.a.mul_nonsing_inv_cancel_left _ G.ha,
      G.b.mul_nonsing_inv_cancel_right _ G.hb]
  refine ⟨r,?_,?_⟩
  case refine_2 =>
    intro i j
    rw [hr]
    obtain ⟨a,ha⟩ := hf (G.twist v i j)
    change P (G.twist v i j) ∈ L
    rw [← ha]
    exact a.property
  have hmem : G.twist (r-p) ∈ G.chart W := by
    rw [G.twist_sub,hr]
    exact hq.affine (G.ground_def _ _) P hp (z := G.twist v) (by
      rw [← G.twist_sub]; exact G.mem_chart hvp)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := E))
  have hz := G.chart_back W hmem φ
  rw [G.back_twist] at hz
  have hl (x : K) : φ (γ x) = x := by
    rw [← mul_one (γ x),← Algebra.smul_def,map_smul,hφ,smul_eq_mul,mul_one]
  rwa [show ((r-p).map γ).map φ = r-p from Matrix.ext fun _ _ => hl _] at hz

end Frames.Generic
end IET.Split
end
