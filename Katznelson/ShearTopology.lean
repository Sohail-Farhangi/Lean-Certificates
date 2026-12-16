module
public import Katznelson.ShearGroup

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

variable {k : ℕ}
theorem pair_cont {X : Type} [TopologicalSpace X] {f : X → G k}
    (hv : Continuous (fun x => (f x).v)) (ht : Continuous (fun x => (f x).t)) :
    Continuous f := (chart k).isInducing.continuous_iff.mpr (hv.prodMk ht)

instance : IsTopologicalGroup (G k) where
  continuous_mul := pair_cont
    ((vc.comp continuous_fst).add (joint_continuous.comp
      ((tc.comp continuous_fst).prodMk (vc.comp continuous_snd))))
    ((tc.comp continuous_fst).add (tc.comp continuous_snd))
  continuous_inv := pair_cont
    (joint_continuous.comp (tc.neg.prodMk vc)).neg tc.neg

def normal (k : ℕ) : Multiplicative (V k) →* G k where
  toFun x := ⟨x.toAdd,0⟩
  map_one' := rfl
  map_mul' x y := G.ext (by simp) (by simp)

theorem central_formula (g : G k) (x : V k) :
    g * (⟨x,0⟩ : G k) * g⁻¹ = ⟨A g.t x,0⟩ := by
  refine G.ext ?_ (by simp)
  simp only [mul_v,mul_t,inv_v,add_zero,map_neg,← A_add,add_neg_cancel,A_zero]
  abel

end Katznelson.Steps.Skew
end
