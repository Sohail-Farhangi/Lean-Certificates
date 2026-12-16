module
public import Katznelson.Exposure

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M N J U : ℕ}

theorem tape_bound (hm : 3 ≤ M) (hu : 2*U+1 ≤ M) (hn : n ≤ M)
    (ht : N ≤ M) (hj : J ≤ M) :
    Fintype.card (Tape n M N J U) ≤ M^((10*n+3)*M) := by
  have hphoto : Fintype.card (Photo n M) = M^(4*n) := by
    simp only [Photo,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mul_one]
    rw [show M * M^2 = M^3 by ring,← pow_mul,← pow_add]
    congr 1
    ring
  have hi : Fintype.card (Instruction n M) ≤ M^(5*n+1) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,hphoto]
    simp only [Off,Fintype.card_fun,Fintype.card_fin]
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm n)).trans
    rw [← pow_succ',← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hv : Fintype.card (Fin N × Fin n × Off n U) ≤ M^(n+2) := by
    simp only [Off,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    apply (Nat.mul_le_mul ht (Nat.mul_le_mul hn (Nat.pow_le_pow_left hu n))).trans
    rw [← pow_succ',← pow_succ']
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,
    hphoto,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  have hh : 0 < M := by omega
  apply (Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hi N).trans (Nat.pow_le_pow_right (by positivity) ht))
    ((Nat.pow_le_pow_left hv J).trans (Nat.pow_le_pow_right (by positivity) hj)))).trans
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact le_of_eq (by congr 1; ring)

end Katznelson.FiniteRotation.Table
end
