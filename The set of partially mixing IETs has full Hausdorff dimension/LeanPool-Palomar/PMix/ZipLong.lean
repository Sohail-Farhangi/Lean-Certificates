module

public import PMix.ZipConcrete

/-! # Intertwining short negative times is sufficient -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

variable {Y : Type*} {G : Motion Y} {f : X → Y}

theorem long_steps (hd : 0 < d)
    (hs : ∀ x, ∀ u ∈ Ioc 0 d, f (H.move (-u) x) = G.move (-u) (f x))
    (t : ℝ) (x : X) : f (H.move t x) = G.move t (f x) := by
  have hn (m : ℕ) (u : ℝ) (hu : 0 ≤ u) (hb : u ≤ m * d) (z : X) :
      f (H.move (-u) z) = G.move (-u) (f z) := by
    induction m generalizing u z with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hb
      rw [le_antisymm hb hu,neg_zero,H.zero,G.zero]
    | succ m ih =>
      rcases hu.eq_or_lt with h|h
      · rw [← h,neg_zero,H.zero,G.zero]
      rcases le_or_gt u d with hv|hv
      · exact hs z u ⟨h,hv⟩
      rw [Nat.cast_succ] at hb
      have ht : u - d ≤ m*d := by linarith
      rw [show -u = -d + -(u-d) by ring,H.add,G.add,ih _ (sub_nonneg.mpr hv.le) ht,
        hs _ d ⟨hd,le_rfl⟩]
  obtain ⟨m,hm⟩ := exists_nat_gt (|t| / d)
  have hb := (div_lt_iff₀ hd).mp hm
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at hb
    apply (G.move (-t)).injective
    rw [← hn m t ht hb.le,← H.add,← G.add,add_neg_cancel,H.zero,G.zero]
  rw [abs_of_nonpos ht] at hb
  simpa only [neg_neg] using hn m (-t) (neg_nonneg.mpr ht) hb.le x

end PMix.Zip
