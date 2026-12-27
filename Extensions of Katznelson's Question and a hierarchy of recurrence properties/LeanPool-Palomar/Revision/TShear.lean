module
public import Revision.TGauge

/-! A change at a higher level reading only the specified lower level. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ} {i j : Fin n} {f : Pool → Pool}

def shear (h : i < j) (hf : Continuous f) : Motion (X n) :=
  (⟨⟨fun x => (x.1,single j (f (x.2 i))*x.2),fun x => (x.1,(single j (f (x.2 i)))⁻¹*x.2),
    fun x => by
      change (_, (single j (f ((single j (f (x.2 i))*x.2) i)))⁻¹ * (single j (f (x.2 i))*x.2)) = _
      rw [Pi.mul_apply,single_other _ h.ne,one_mul,inv_mul_cancel_left]
    ,fun x => by
      change (_,single j (f (((single j (f (x.2 i)))⁻¹*x.2) i)) * ((single j (f (x.2 i)))⁻¹*x.2)) = _
      rw [Pi.mul_apply,Pi.inv_apply,single_other _ h.ne,inv_one,one_mul,mul_inv_cancel_left]⟩,
  continuous_fst.prodMk (((single_cont j).comp (hf.comp ((continuous_apply i).comp continuous_snd))).mul continuous_snd),
  continuous_fst.prodMk (((single_cont j).comp (hf.comp ((continuous_apply i).comp continuous_snd))).inv.mul continuous_snd)⟩ :
    X n ≃ₜ X n)

@[simp] theorem shear_apply (h : i < j) (hf : Continuous f) (x : X n) :
    (shear h hf).home x = (x.1,single j (f (x.2 i))*x.2) := rfl

theorem shear_tri (h : i < j) (hf : Continuous f) : Tri (shear h hf) 0 := by
  refine ⟨by simp,fun k x y hh => ?_⟩
  by_cases he : k = j
  · subst k
    simp [hh.2 i h,mul_assoc]
  simp [single_other _ he]

theorem shear_D (h : i < j) (hf : Continuous f) : tilt (shear h hf) (D n) = D n := by
  apply mul_inv_eq_of_eq_mul
  apply eq_of_home
  intro x
  rfl

theorem shear_J (h : i < j) (hf : Continuous f) (k : Fin n) (t : Token)
    (ht : ∀ x, f (sign t * x) = f x) : tilt (shear h hf) (J k t) = J k t := by
  apply mul_inv_eq_of_eq_mul
  apply eq_of_home
  intro x
  have hu : f ((key k t * x.2) i) = f (x.2 i) := by
    by_cases he : i = k
    · subst k; simp [key,ht]
    simp [key,single_other _ he]
  simp only [prod_home,shear_apply,J,L_apply,hu,← mul_assoc,key_ctr k t (single j _)]

end Katznelson.Stack
end
