module
public import Katznelson.Survey

/-! The table is one global table even though both starts and
reset letters range over large product groups. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable (H : Rows n M s)
theorem sizeV : Fintype.card H.V ≤ M^(12*n*M) := by
  unfold V
  rw [Fintype.card_pi,pow_mul]
  simpa using prod_le_prod (s := univ) (f := fun l => Fintype.card (H.D l))
    (g := fun _ => M^(12*n)) (fun l _ => H.cheap l)

theorem sizeL (hM : 2 ≤ M) (hn : 2*n ≤ M) : Fintype.card H.Letter ≤ M^(12*n+2) := by
  unfold Letter
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_sigma]
  have hs : ∑ l, Fintype.card (H.D l) ≤ M*M^(12*n) := by
    simpa using sum_le_sum (s := univ) (g := fun _ => M^(12*n)) (fun l _ => H.cheap l)
  have hu : M ≤ M*M^(12*n) := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ 2 * (M * M^(12*n)) := by omega
    _ ≤ M * (M * M^(12*n)) := Nat.mul_le_mul_right _ hM
    _ = M^(12*n+2) := by ring

theorem sizeListing (hM : 2 ≤ M) (hn : 2*n ≤ M) (hU : 2*U+1 ≤ M) (hN : N ≤ M)
    (hJ : J ≤ M) : Fintype.card (H.Listing N J U) ≤ M^((30*n+10)*M) := by
  have hm : 0 < M := by omega
  have hk : Fintype.card (Fin N × Fin n × Displacements n U) ≤ M^(n+2) := by
    simp only [Displacements,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    apply (Nat.mul_le_mul hN (Nat.mul_le_mul (show n ≤ M by omega)
      (Nat.pow_le_pow_left hU n))).trans
    exact le_of_eq (by ring)
  unfold Listing
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin]
  apply (Nat.mul_le_mul H.sizeV (Nat.mul_le_mul (Nat.pow_le_pow_left (H.sizeL hM hn) N)
    (Nat.pow_le_pow_left hk J))).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right hm
  nlinarith [Nat.mul_le_mul_left (12*n+2) hN,Nat.mul_le_mul_left (n+2) hJ]


theorem counted {b C : ℕ} (hb : 2 ≤ b) (hc : 2*C ≤ b) (hc' : 0 < C)
    (hn : 2*n ≤ b) (hu : 2*U+1 ≤ b) (hj : J = b^2) (hN : N = C*J)
    (hM : M = 2*N) (hP : 12*(30*n+10)*C < P) :
    Fintype.card (H.Listing N J U) ^ 2 < b^(J*P) := by
  have hb' : b ≤ J := by rw [hj]; nlinarith
  have hj' : J ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left _ hc'
  have hm : M ≤ b^3 := by
    rw [hM,hN,hj,← mul_assoc,show b^3=b*b^2 by ring]
    exact Nat.mul_le_mul_right _ hc
  have he := H.sizeListing (by omega) (by omega) (hu.trans (by omega)) (by omega : N ≤ M)
    (by omega : J ≤ M)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (he.trans
    (Nat.pow_le_pow_left hm _)) 2)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right hb
  rw [hM,hN]
  convert Nat.mul_lt_mul_of_pos_left hP (show 0 < J by omega) using 1
  ring

end Katznelson.FiniteRotation.Rows
end
