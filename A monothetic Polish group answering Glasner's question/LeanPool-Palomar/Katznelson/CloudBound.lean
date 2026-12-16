module
public import Katznelson.Record

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ} (H : Rows n M s) {z : H.Seed P}

theorem trace_limit (hc : H.Screen N J U (R+16) z) {ν : ℝ}
    (hM : 4*N ≤ M) (hp : 0 < M)
    (hm : J*(2*U+1)+2*U ≤ M^2) (hg : (J:ℝ)*(2*U+1) ≤ ν*N)
    (j : Fin n) : Limited (H.Edge j z U R) N ν := by
  intro f d h
  by_contra! hl
  have hd : ∀ t < N, |d t| ≤ 1 := fun t ht => H.edge_bound _ _ _ (h t ht)
  have hgt : (↑(J*(2*U+1)) : ℤ) < drift d N := by
    exact_mod_cast (hg.trans_lt hl)
  choose v hv using fun t : Fin J =>
    first_visit hd (milestone U t) (by unfold milestone; positivity)
      ((Int.ofNat_le.mpr (Nat.mul_le_mul_right _ t.isLt.le)).trans_lt hgt)
  obtain ⟨b₀,hb₀⟩ := H.many_full (f 0)
  obtain ⟨g,w,a,r,haf,hw,ht⟩ := H.record hp h b₀
  choose k hk using fun t : Fin J => (h (v t) (v t).isLt).1
  choose o ho using fun t : Fin J => (hk t).2
  let b : H.Listing N J U := (g 0,a,fun t => (v t,k t,o t))
  have hs (t : Fin J) : H.seen b t = g (v t) := H.located haf _ (v t).isLt.le
  apply hc (b,w,r)
  · constructor
    swap
    · let Q := univ.filter fun l => (f 0).w b₀ l = 1
      have hu : Q ∪ H.free a ⊆ univ := subset_univ _
      have hi := card_le_card hu
      rw [card_univ,Fintype.card_fin] at hi
      have hu' := card_union_add_card_inter Q (H.free a)
      have hg : Q ∩ H.free a ⊆ H.kept (b,w,r) := fun l hl =>
        mem_filter.mpr ⟨(mem_inter.mp hl).2, hw l (mem_filter.mp (mem_inter.mp hl).1).2⟩
      have := card_le_card hg
      change M ≤ 2*Q.card at hb₀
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

end Katznelson.FiniteRotation.Rows
end
