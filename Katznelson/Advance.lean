module
public import Katznelson.Expand

/-! Three estimates for extending a prefix: freezing the new input,
rotating on an assigned step, and sampling its right multiplier. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

namespace Extension
variable {k : ℕ} {ε : ℝ} {A : Frame} (E : Extension k ε A)

theorem freeze {a : ℕ} (ha : a ≤ k) (x : ℤ) (w : Spin) {t : ℤ} (ht : |(t:ℝ)| ≤ A.T) :
    dist (E.next.F a (x+t) w) (A.F a (x+t) (E.more x w)) ≤ ε := by
  rw [E.step _ _ ha]
  exact E.mod _ _ _ _ _ (E.V.slow x t ht)
    (E.H.slow x t (ht.trans (Nat.cast_le.mpr E.long))) _ ha _

theorem rotate {t : ℤ} (ht : t ∈ E.V.S) (x : ℤ) (w : Spin) :
    dist (E.next.F 0 (x+t) w) (rot (root 4)*E.next.F 0 x w) ≤ ε := by
  obtain ⟨_,hd,hb⟩ := E.V.legal t ht
  have h := E.mod _ _ _ _ w (E.V.act x t ht) (E.H.slow x t hb.le) 0
    (Nat.zero_le _) x
  rw [E.step _ _ (Nat.zero_le _),E.step _ _ (Nat.zero_le _),period_mul (A.per 0) hd x]
  rw [E.P.left,mul_assoc,A.rotates] at h
  exact h

theorem grid (x : ℤ) (l : Fin E.H.m) (w : Spin) :
    E.more (x+(l.val:ℤ)*E.V.N) w =
      E.P.P (E.V.z x) w * E.H.h (x+(l.val:ℤ)*E.V.N) := by
  rw [more,period_mul E.V.per (dvd_mul_left _ _) x]

theorem replace_right {a : ℕ} (ha : a ≤ k) (x u : ℤ) (w h : Spin)
    (l : Fin E.H.m) (hd : dist (E.H.h (x+(l.val:ℤ)*E.V.N)) h < E.δ) :
    dist (A.F a u (E.more (x+(l.val:ℤ)*E.V.N) w))
      (A.F a u (E.P.P (E.V.z x) w * h)) ≤ ε := by
  rw [E.grid]
  exact E.mod _ _ _ _ _ (by rw [dist_self]; exact E.pos) hd _ ha _

end Extension

end Katznelson.Tower
end
