module

public import Sharp.Density

/-! # Finite recurrence blocks -/

@[expose] public section

noncomputable section
open Finset Real Filter Topology

namespace Sharp

/-- A Hamming cube with an even distance, a precise exponent and an error allowance. -/
structure Block where
  n : ℕ
  d : ℕ
  p : ℝ
  err : ℝ
  dp : 0 < d
  dn : d < n
  ev : Even d
  big : 2 < p
  dist : (d:ℝ) = (1-1/p)*n
  error : 0 < err
  lower : ∀ B : Finset (Cube n), 2 ^ (1-p) * dens B ^ p - err ≤ edgeProb B d

namespace Block

variable (b : Block)

theorem dim : 0 < b.n := b.dp.trans b.dn

theorem pos : 0 < b.p := lt_trans (by norm_num) b.big

theorem ge_one : 1 ≤ b.p := le_trans (by norm_num) b.big.le

theorem above_half : (b.n:ℝ) < 2*b.d := by
  have h : (0:ℝ) < b.n := by exact_mod_cast b.dim
  have a := b.pos
  rw [b.dist]
  field_simp
  nlinarith [b.big]

theorem coef (p x : ℝ) (hx : 0 ≤ x) :
    (2:ℝ)^(1-p)*x^p = 2*(x/2)^p := by
  rw [Real.div_rpow hx (by norm_num), Real.rpow_sub (by norm_num : (0:ℝ)<2),
    Real.rpow_one]
  ring

end Block

theorem make_block (p ε : ℝ) (hp : 2 < p) (he : 0 < ε)
    (hq : ∃ A B : ℕ, 0 < B ∧ p = A / (B:ℝ)) (L : ℕ) :
    ∃ b : Block, b.p = p ∧ b.err = ε ∧ L ≤ b.n := by
  obtain ⟨A,B,hB,rfl⟩ := hq
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hba : B < A := by
    have h := (lt_div_iff₀ hb).mp hp
    exact_mod_cast (by linarith : (B:ℝ) < A)
  have ha : (0:ℝ) < A := by exact_mod_cast hB.trans hba
  have hsmall : 1/((A:ℝ)/B) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) hp
  obtain ⟨C,hC,N,hN⟩ := density_Frankl_Rodl (by positivity) hsmall
  have ht : Tendsto (fun n => C*logErr n) atTop (𝓝 0) := by simpa using logErr_tendsto.const_mul C
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  let r := M+N+L+1
  let n := 2*r*A
  let d := 2*r*(A-B)
  have hr : 0 < r := by unfold r; omega
  have hn : r ≤ n := by
    unfold n
    exact le_trans (by omega : r ≤ 2*r) (Nat.le_mul_of_pos_right _ (by omega))
  have hd : 0 < d := by unfold d; exact Nat.mul_pos (by omega) (by omega)
  have hdn : d < n := Nat.mul_lt_mul_of_pos_left (by omega : A-B < A) (by omega)
  have hev : Even d := by unfold d; rw [mul_assoc]; exact even_two_mul _
  have eq : (d:ℝ) = (1-1/((A:ℝ)/B))*n := by
    unfold d n
    rw [Nat.cast_mul, Nat.cast_sub hba.le]
    push_cast
    field_simp
  have herr : C * logErr n < ε := hM n (by unfold r at hn; omega)
  refine ⟨⟨n,d,_,ε,hd,hdn,hev,hp,eq,he,?_⟩,rfl,rfl,by change L ≤ n; unfold r at hn; omega⟩
  intro S
  rw [Block.coef _ _ (dens_nn S)]
  have h := hN n (by unfold r at hn; omega) d eq hev S
  rw [one_div_one_div] at h
  exact (sub_le_sub_left herr.le _).trans h

end Sharp
