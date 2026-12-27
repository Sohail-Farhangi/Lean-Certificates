module
public import Revision.DGPanel

/-! Choose the vector dimension before the threshold, for the 64 control channels. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
open Classical


variable {n M s N J U P R : ℕ} (H : Rows n M s)

theorem counted_cells {b C : ℕ} (hb : 2 ≤ b) (hc : 128*C ≤ b) (hc' : 0 < C)
    (hn : 2*n ≤ b) (hu : 2*U+1 ≤ b) (hj : J = b^2) (hN : N = C*J)
    (hM : M = 128*N) (hP : 768*(30*n+14)*C < P) :
    Fintype.card (H.Tape N J U) ^ 2 < b^(J*P) := by
  have hb' : b ≤ J := by rw [hj]; nlinarith
  have hj' : J ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left _ hc'
  have hm : M ≤ b^3 := by
    rw [hM,hN,hj,← mul_assoc,show b^3=b*b^2 by ring]
    exact Nat.mul_le_mul_right _ hc
  have he := H.sizeListing (by omega) (by omega) (hu.trans (by omega)) (by omega : N ≤ M)
    (by omega : J ≤ M)
  have hMM : M+1 ≤ M^2 := by nlinarith
  have he' : Fintype.card (H.Tape N J U) ≤ M^((30*n+14)*M) := by
    unfold Tape Digit
    rw [Fintype.card_prod,Fintype.card_prod (Fin M → Fin (M+1)) (Fin N → Fin (M+1))]
    have hd (k : ℕ) : Fintype.card (Fin k → Fin (M+1)) = (M+1)^k := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rw [hd,hd]
    apply (Nat.mul_le_mul he (Nat.mul_le_mul (Nat.pow_le_pow_left hMM M)
      (Nat.pow_le_pow_left hMM N))).trans
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    nlinarith
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (he'.trans
    (Nat.pow_le_pow_left hm _)) 2)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right hb
  rw [hM,hN]
  convert Nat.mul_lt_mul_of_pos_left hP (show 0 < J by omega) using 1
  ring


variable {z : H.Seed P}

theorem trace_cells (hc : H.Screen N J U (R+16) z) {ν : ℝ}
    (hM : 128*N ≤ M) (hp : 0 < M)
    (hm : J*(2*U+1)+2*U ≤ M^2) (hg : (J:ℝ)*(2*U+1) ≤ ν*N)
    (j : Fin n) : Limited (H.Step64 j z U R) N ν := by
  intro f d h
  by_contra! hl
  have hd : ∀ t < N, |d t| ≤ 1 := fun t ht => H.step64_bound _ _ _ (h t ht)
  have hgt : (↑(J*(2*U+1)) : ℤ) < drift d N := by
    exact_mod_cast (hg.trans_lt hl)
  choose v hv using fun t : Fin J =>
    first_visit hd (milestone U t) (by unfold milestone; positivity)
      ((Int.ofNat_le.mpr (Nat.mul_le_mul_right _ t.isLt.le)).trans_lt hgt)
  obtain ⟨b₀,hb₀⟩ := H.many_cells (f 0)
  obtain ⟨g,w,a,r,haf,hw,ht⟩ := H.record64 hp h b₀
  choose k hk using fun t : Fin J => (h (v t) (v t).isLt).1
  choose o ho using fun t : Fin J => (hk t).2
  let b : H.Listing N J U := (g 0,a,fun t => (v t,k t,o t))
  have hs (t : Fin J) : H.seen b t = g (v t) := H.located haf _ (v t).isLt.le
  apply hc (b,w,r)
  · constructor
    swap
    · let Q := univ.filter fun l => ((f 0).p b₀).w true l = 1
      have hu : Q ∪ H.free a ⊆ univ := subset_univ _
      have hi := card_le_card hu
      rw [card_univ,Fintype.card_fin] at hi
      have hu' := card_union_add_card_inter Q (H.free a)
      have hg : Q ∩ H.free a ⊆ H.kept (b,w,r) := fun l hl =>
        mem_filter.mpr ⟨(mem_inter.mp hl).2, hw l (mem_filter.mp (mem_inter.mp hl).1).2⟩
      have := card_le_card hg
      change M ≤ 64*Q.card at hb₀
      have := H.free_card a
      omega
    rintro ⟨t,q⟩ ⟨u,q'⟩ l l' hfree he
    change (H.key (k t) (H.seen b t) (decode (o t)) l,q) =
      (H.key (k u) (H.seen b u) (decode (o u)) l',q') at he
    rw [hs,hs] at he
    obtain ⟨he₁,rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl,_,hr⟩ := H.read _ _ _ _ _ _ _ _ he₁
    have hu := hr j (hk t).1
    rw [H.reading haf hfree _ (v t).isLt.le,H.reading haf hfree _ (v u).isLt.le,
      hv,hv,add_sub_assoc,add_sub_assoc] at hu
    have ht := apart (hm.trans_lt (H.large l j)) (decode_bound (o t) j)
      (decode_bound (o u) j) (t := t) (u := u)
      (by simp only [Int.cast_sub]; exact add_left_cancel hu)
    exact ⟨Prod.ext ht rfl,rfl⟩
  rintro ⟨t,q⟩
  change ‖∑ l, ((luminance (H.replay w a r (v t) l) : ℂ) *
    H.c (k t) (H.seen b t) l) * entry z (H.key (k t) (H.seen b t) (decode (o t)) l,q)‖ ≤ _
  rw [hs]
  simp only [mul_assoc]
  have he := H.tracked_signal hp (ht (v t) (v t).isLt.le)
    (by have := (v t).isLt; omega) z (k t) (decode (o t)) q
  rw [norm_sub_rev] at he
  push_cast
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he (ho t (q,b₀))).trans (by linarith))


def Atlas64 (z : H.Seed P) (U R : ℕ) (ν : ℝ) :=
  ∃ g : Fin n → H.Board64 → ℝ, ∀ i x y e, H.Step64 i z U R x y e →
    |g i y - g i x - (e:ℝ)| ≤ ν

theorem atlas64_exists (n U : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ P : ℕ, 0 < P ∧ ∀ R M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧ 3*n ≤ M ∧
      ∀ s : ℕ, ∀ H : Rows n M s, ∃ z : H.Seed P, H.Atlas64 z U R ν := by
  obtain ⟨C,hC⟩ := exists_nat_gt (((2:ℝ)*U+1)/ν)
  have hc : 0 < C := by exact_mod_cast (show (0:ℝ) < C from lt_trans (by positivity) hC)
  have hc' : 2*U+1 < ν*(C:ℝ) := by rw [mul_comm ν]; exact (div_lt_iff₀ hν).mp hC
  let P := 768*(30*n+14)*C+1
  refine ⟨P,Nat.succ_pos _,fun R M₀ => ?_⟩
  let b := 2 + 128*C + 3*n + (2*U+1) + 2*(4*(R+16)+1)^2 + M₀
  let J := b^2
  let N := C*J
  let M := 128*N
  have hb : 2 ≤ b := by unfold b; omega
  have hJ : b ≤ J := by unfold J; nlinarith
  have hN : J ≤ N := Nat.le_mul_of_pos_left _ hc
  have hM : b ≤ M := by unfold M; omega
  have hu : 2*U+1 ≤ b := by unfold b; omega
  have hn : 3*n ≤ b := by unfold b; omega
  refine ⟨M,le_trans (show M₀ ≤ b by unfold b; omega) hM,hn.trans hM,fun s H => ?_⟩
  have he := H.counted_cells (J := J) (N := N) hb (by unfold b; omega) hc (by omega)
    hu rfl rfl rfl (show 768*(30*n+14)*C < P by unfold P; omega)
  have hs : (4*(R+16)+1)^2*b ≤ N/2+1 := by
    have := Nat.mul_le_mul_right b (show 2*(4*(R+16)+1)^2 ≤ b by unfold b; omega)
    rw [mul_assoc,← sq] at this
    change 2*((4*(R+16)+1)^2*b) ≤ J at this
    omega
  obtain ⟨z,hz⟩ := H.screen_exists hs he
  have hm : J*(2*U+1)+2*U ≤ M^2 := by
    have hu' := hu.trans (hJ.trans hN)
    unfold M
    nlinarith [Nat.mul_le_mul hN hu']
  have hg : (J:ℝ)*(2*U+1) ≤ ν*N := by
    unfold N
    rw [Nat.cast_mul,← mul_assoc,mul_comm _ (J:ℝ)]
    exact mul_le_mul_of_nonneg_left hc'.le (by positivity)
  choose g gh using fun i => heights (show 0 < N by omega) hν
    (H.step64_bound) H.step64_rev (H.trace_cells hz le_rfl (by omega) hm hg i)
  exact ⟨z,g,gh⟩

end Katznelson.FiniteRotation.Rows
end
