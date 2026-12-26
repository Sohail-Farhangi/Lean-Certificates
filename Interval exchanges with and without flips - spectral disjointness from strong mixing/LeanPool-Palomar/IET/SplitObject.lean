module

public import IET.SplitNormalized
public import IET.SplitEncoding

/-! # The homogeneous affine-point problem as a rational section -/

@[expose] public section
noncomputable section
namespace IET.Split.Frames.Generic

open Matrix
variable {ι κ K E : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Generic ι κ K E)

local notation "γ" => algebraMap K E

theorem injective : Function.Injective G.twist := by
  intro u v h
  have he := congrArg G.back h
  rw [G.back_twist,G.back_twist] at he
  exact Matrix.ext fun i j => (algebraMap K E).injective (congrArg (fun r => r i j) he)

theorem twist_smul (c : K) (v : Matrix ι κ K) :
    G.twist (c • v) = γ c • G.twist v := by
  have he : (c • v).map γ = γ c • v.map γ := by
    ext; exact map_mul γ _ _
  simp only [twist,he,Matrix.mul_smul,Matrix.smul_mul]

def observe (i : ι × κ) : Matrix ι κ K →ₗ[K] E where
  toFun v := G.twist v i.1 i.2
  map_add' u v := by
    have he : G.twist (u+v) = G.twist u + G.twist v := by
      rw [← sub_eq_iff_eq_add,← G.twist_sub,add_sub_cancel_right]
    rw [he]; rfl
  map_smul' c v := by
    rw [G.twist_smul]
    exact (Algebra.smul_def c _).symm

def diff (p : Matrix ι κ K) : Matrix ι κ K × K →ₗ[K] Matrix ι κ K :=
  LinearMap.fst K _ _ - (LinearMap.snd K _ _).smulRight p

def observation (i : ι × κ) : Matrix ι κ K × K →ₗ[K] E :=
  (G.observe i).comp (LinearMap.fst K _ _)

def affineObject (W : Submodule K (Matrix ι κ K)) (p : Matrix ι κ K) :
    Object K E (Matrix ι κ K × K) (Tag ι κ) (ι × κ) where
  Y := tag (normQ (G.chart W)) (G.twist p)
  D := W.comap (diff p) ⊓ ⨅ i,
    (G.ground (normQ (G.chart W)) p).toSubalgebra.toSubmodule.comap (G.observation i)
  ℓ := LinearMap.snd K _ _
  obs := G.observation

theorem mem_affine (W : Submodule K (Matrix ι κ K)) (p : Matrix ι κ K)
    (a : Matrix ι κ K × K) :
    a ∈ (G.affineObject W p).D ↔ a.1 - a.2 • p ∈ W ∧
      ∀ i : ι × κ, G.twist a.1 i.1 i.2 ∈ G.ground (normQ (G.chart W)) p := by
  unfold affineObject
  rw [Submodule.mem_inf,Submodule.mem_iInf]
  rfl

theorem valid [CharZero K] [CharZero E] (W : Submodule K (Matrix ι κ K))
    (p v : Matrix ι κ K) (hvp : v - p ∈ W) (hv : Infinitesimal W p v) :
    (G.affineObject W p).Valid := by
  refine ⟨fun a ha => ((G.mem_affine W p a).mp ha).2,?_⟩
  obtain ⟨w,hw,hw'⟩ := G.descend W p v hvp hv _ (normQ_chart _)
  refine ⟨(w,1),(G.mem_affine W p _).mpr ⟨?_,fun i => hw' _ _⟩,one_ne_zero⟩
  simpa only [one_smul] using hw

end IET.Split.Frames.Generic
end
