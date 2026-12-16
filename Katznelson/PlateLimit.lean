module
public import Katznelson.PlateWalk

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M N J P R K D : ℕ} [NeZero M] {s : Rates n} {z : Paint n M P}
    {r ε : ℝ}

theorem limited (hc : Screen s N J (K+D) R z) (hn : N ≤ M)
    (hg : (J:ℝ)*(2*((K:ℝ)+D+1)+1) ≤ ε*N) (hr : 0 ≤ r)
    (hR : 2^n*(r+K*(8+cost n)+2*cost n) ≤ (R:ℝ))
    (j : Fin n) : Limited (Edge z s K D r j) N ε := by
  intro f e h
  by_contra! hl
  let U := K+D
  have he : ∀ t < N, |e t| ≤ 1 := fun t ht => edge_bound _ _ _ (h t ht)
  have hgt : (↑(J*(2*(U+1)+1)) : ℤ) < drift e N := by
    unfold U
    exact_mod_cast (hg.trans_lt hl)
  choose v hv using fun t : Fin J =>
    Rows.first_visit he (Rows.milestone (U+1) t) (by unfold Rows.milestone; positivity)
      ((Int.ofNat_le.mpr (Nat.mul_le_mul_right _ t.isLt.le)).trans_lt hgt)
  choose! d hd using fun t (ht : t < N) => (h t ht).2.2
  have hp : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨x,a,ha,hh⟩ := recorded hp (fun t ht => (hd t ht).1)
  choose k hk using fun t : Fin J => regional hr (h (v t) (v t).isLt).1
  choose u hu using fun t => (hk t).2
  choose o ho using fun t => encode (hu t).1
  let b : Tape n M N J U := (x,a,fun t => (v t,k t,o t))
  apply hc b
  · refine ⟨j,fun t => ⟨(hk t).1,fun l hl => ?_⟩⟩
    have ha' : ∀ t : Fin N, decode (a t).1 j = e t :=
      fun t => by rw [ha]; exact (hd t t.isLt).2
    exact (reading ha' hl x s (v t) (v t).isLt.le).trans (by rw [hv])
  apply quiet_of_near (v := fun t => f (v t)) _ _ hR
  · intro t l
    exact (hh _ (v t).isLt.le l).mono (err_high hp ((v t).isLt.le.trans hn))
  intro t q
  change ‖F z (k t) (f (v t)) (decode (o t)) q‖ ≤ _
  rw [ho]
  exact (hu t).2 q

end Katznelson.FiniteRotation.Table
end
