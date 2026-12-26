module

public import IET.SplitGeneric
public import IET.SplitDifferential
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Infinitesimal orbits over the generic frame field -/

@[expose] public section
noncomputable section
namespace IET.Split.Frames

open Matrix
variable {ι κ j K E : Type*} [Field K] [Field E] [Algebra K E]
local notation "γ" => algebraMap K E

theorem map_minus {F C D : Type*} [AddCommGroup C] [AddCommGroup D] [FunLike F C D]
    [AddMonoidHomClass F C D] (f : F) (v w : Matrix ι κ C) :
    (v-w).map f = v.map f - w.map f := by ext; exact map_sub _ _ _

theorem expand_right [Fintype j] (φ : E →ₗ[K] K) (u : Matrix ι j E) (v : Matrix j κ K) :
    (u * v.map γ).map φ = u.map φ * v := by
  ext i k
  simp only [Matrix.map_apply,mul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem expand_left [Fintype j] (φ : E →ₗ[K] K) (u : Matrix ι j K) (v : Matrix j κ E) :
    (u.map γ * v).map φ = u * v.map φ := by
  ext i k
  simp only [Matrix.map_apply,mul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

theorem deriv_mul [Fintype j] (D : Derivation ℤ E E) (u : Matrix ι j E) (v : Matrix j κ E) :
    (u * v).map D = u.map D * v + u * v.map D := by
  ext i k
  simp only [Matrix.map_apply,mul_apply,Matrix.add_apply,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm (v t k)]

namespace Generic

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (G : Generic ι κ K E)

def twist (v : Matrix ι κ K) : Matrix ι κ E := G.a * v.map γ * G.b⁻¹
def back (v : Matrix ι κ E) : Matrix ι κ E := G.a⁻¹ * v * G.b
def chart (W : Submodule K (Matrix ι κ K)) : Submodule E (Matrix ι κ E) :=
  Submodule.span E (G.twist '' (W : Set (Matrix ι κ K)))

theorem twist_sub (v w : Matrix ι κ K) : G.twist (v-w) = G.twist v - G.twist w := by
  simp only [twist,map_minus, Matrix.mul_sub,Matrix.sub_mul]

theorem back_twist (v : Matrix ι κ K) : G.back (G.twist v) = v.map γ := by
  unfold back twist
  rw [← Matrix.mul_assoc,G.a.nonsing_inv_mul_cancel_left _ G.ha,
    G.b.nonsing_inv_mul_cancel_right _ G.hb]

theorem right_cancel (v : Matrix ι κ K) : G.twist v * G.b = G.a * v.map γ :=
  G.b.nonsing_inv_mul_cancel_right _ G.hb

theorem left_cancel (v : Matrix ι κ K) : G.a⁻¹ * G.twist v = v.map γ * G.b⁻¹ := by
  unfold twist
  rw [← Matrix.mul_assoc,G.a.nonsing_inv_mul_cancel_left _ G.ha]

theorem back_zero (z : Matrix ι κ E) (hz : G.back z = 0) : z = 0 := by
  have he := congrArg (fun t => G.a * t * G.b⁻¹) hz
  change G.a * (G.a⁻¹ * z * G.b) * G.b⁻¹ = G.a * 0 * G.b⁻¹ at he
  rwa [← Matrix.mul_assoc,G.a.mul_nonsing_inv_cancel_left _ G.ha,
    G.b.mul_nonsing_inv_cancel_right _ G.hb,Matrix.mul_zero,Matrix.zero_mul] at he

theorem mem_chart {W : Submodule K (Matrix ι κ K)} {w : Matrix ι κ K} (h : w ∈ W) :
    G.twist w ∈ G.chart W := Submodule.subset_span ⟨_,h,rfl⟩

theorem chart_back (W : Submodule K (Matrix ι κ K)) {z : Matrix ι κ E} (hz : z ∈ G.chart W)
    (φ : E →ₗ[K] K) : (G.back z).map φ ∈ W := by
  suffices ∀ c : E, (c • G.back z).map φ ∈ W by simpa only [one_smul] using this 1
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    intro c
    rw [back_twist]
    have he : (c • w.map γ).map φ = φ c • w := by
      ext i k
      change φ (c * γ (w i k)) = φ c * w i k
      rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    rw [he]
    exact W.smul_mem _ hw
  | zero => intro c; simp [back]
  | add x y _ _ hx hy =>
    intro c
    unfold back at *
    rw [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.map_add φ (map_add φ)]
    exact W.add_mem (hx c) (hy c)
  | smul a x _ hx =>
    intro c
    simpa only [back,Matrix.mul_smul,Matrix.smul_mul,smul_smul] using hx (c*a)

theorem derivative (D : Derivation ℤ E E) (hd : ∀ c : K, D (γ c) = 0)
    (v : Matrix ι κ K) :
    G.back ((G.twist v).map D) = (G.a⁻¹ * G.a.map D) * v.map γ -
      v.map γ * (G.b⁻¹ * G.b.map D) := by
  have he := congrArg (fun z => z.map D) (G.right_cancel v)
  have h0 : (v.map γ).map D = 0 := by ext; exact hd _
  rw [deriv_mul,deriv_mul,h0,Matrix.mul_zero,add_zero] at he
  unfold back
  rw [Matrix.mul_assoc,eq_sub_of_add_eq he,Matrix.mul_sub,← Matrix.mul_assoc,
    ← Matrix.mul_assoc (G.a⁻¹) (G.twist v),G.left_cancel,Matrix.mul_assoc (v.map γ)]


def Infinitesimal (W : Submodule K (Matrix ι κ K)) (p v : Matrix ι κ K) :=
  ∀ (a : Matrix ι ι K) (b : Matrix κ κ K),
    (∀ w ∈ W, a * w - w * b ∈ W) → a * p - p * b ∈ W → a * v = v * b

theorem detects [CharZero E] (W : Submodule K (Matrix ι κ K)) (p v : Matrix ι κ K)
    (hv : Infinitesimal W p v)
    (L : IntermediateField K E)
    (ht : ∀ D : Derivation ℤ E E, (∀ a : L, D (algebraMap L E a) = 0) →
      (∀ w ∈ W, (G.twist w).map D ∈ G.chart W) ∧ (G.twist p).map D ∈ G.chart W)
    (i : ι) (k : κ) : IsAlgebraic L (G.twist v i k) := by
  obtain ⟨s,hs,hgen⟩ := G.gen
  have := hs.to_subtype
  apply derivation_detects s (larger_base s hgen L)
  intro D hd
  suffices (G.twist v).map D = 0 by exact congrArg (fun z => z i k) this
  apply G.back_zero
  ext r t
  change G.back ((G.twist v).map D) r t = 0
  by_contra hn
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero K hn
  have hdk (c : K) : D (γ c) = 0 := hd (algebraMap K L c)
  let a := (G.a⁻¹ * G.a.map D).map φ
  let b := (G.b⁻¹ * G.b.map D).map φ
  have e (u : Matrix ι κ K) : (G.back ((G.twist u).map D)).map φ = a * u - u * b := by
    rw [G.derivative D hdk, map_minus, expand_left,expand_right]
  obtain ⟨hw,hp⟩ := ht D hd
  have he := hv a b (fun w hw' => by rw [← e]; exact G.chart_back W (hw w hw') φ)
    (by rw [← e]; exact G.chart_back W hp φ)
  apply hφ
  have h := e v
  rw [he,sub_self] at h
  exact congrArg (fun z => z r t) h

end Generic
end IET.Split.Frames
end
