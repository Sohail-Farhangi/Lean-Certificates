module
public import Katznelson.RouteRegister

/-! The high-address law is exactly uniform under one period of the structural digit. Each packet occurs equally often, independent of the masks at that rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

namespace Dial
variable {G : Type} [AddCommGroup G] [Fintype G] (d : Dial G)

def product : ((Fin 1000 × G) × Fin 128) ≃ Fin (1000*Nat.card G*128) :=
  ((((Equiv.refl _).prodCongr (Equiv.ofBijective d.num d.bijective)).trans
    finProdFinEquiv).prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem read_product (j : Fin 1000) (x : G) (r : Fin 128) :
    d.read (d.product ((j,x),r)).val = x := by
  change d.read (finProdFinEquiv (finProdFinEquiv (j,d.num x),r)).val = _
  rw [finProdFinEquiv_apply_val]
  dsimp only
  rw [finProdFinEquiv_apply_val]
  push_cast
  exact d.code_shift _ _ _ r.isLt

theorem sum (f : G → ℝ) :
    ∑ i ∈ range (width G), f (d.read i) = 1000*128 * ∑ x, f x := by
  rw [show width G = 1000*Nat.card G*128 by unfold width; ring]
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (d.read i))]
  rw [← d.product.sum_comp (fun k => f (d.read k.val)), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,d.read_product,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_sum]
  push_cast
  ring

end Dial

end Katznelson.Routing
end
