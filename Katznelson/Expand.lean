module
public import Katznelson.Frame

/-! Enlarge the prefix. The tolerance is chosen after all earlier
maps, but before the new period or its two input words. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

theorem period_mul {Y : Type} {f : ℤ → Y} {x y : ℤ}
    (h : Function.Periodic f x) (hd : x ∣ y) : Function.Periodic f y := by
  obtain ⟨a,rfl⟩ := hd
  rw [mul_comm]
  simpa using h.int_mul a

structure Extension (k : ℕ) (ε : ℝ) (A : Frame) where
  P : Fusion A.b
  δ : ℝ
  pos : 0 < δ
  mod : ∀ u v h h' w : Spin, dist u v < δ → dist h h' < δ →
    ∀ a ≤ k, ∀ t : ℤ, dist (A.F a t (P.P u w*h)) (A.F a t (P.P v w*h')) ≤ ε
  V : Wave A.T P.s k δ ε
  H : Tempo V.N δ ε

namespace Extension
variable {k : ℕ} {ε : ℝ} {A : Frame} (E : Extension k ε A)

theorem exists_ext (A : Frame) (k : ℕ) (hε : 0 < ε) : Nonempty (Extension k ε A) := by
  obtain ⟨P⟩ := fusion A.order
  obtain ⟨δ,hδ,hm⟩ := A.modulus P k hε
  obtain ⟨V⟩ := wave A.pos P.order k hδ hε
  obtain ⟨H⟩ := tempo V.pos hδ hε
  exact ⟨P,δ,hδ,hm,V,H⟩

def more (x : ℤ) (w : Spin) := E.P.P (E.V.z x) w * E.H.h x

theorem divN : A.T ∣ E.H.m*E.V.N :=
  E.V.divides.trans (dvd_mul_left _ _)

theorem long : A.T ≤ E.V.N := Nat.le_of_dvd E.V.pos E.V.divides

theorem growth : A.T < E.H.m*E.V.N := by
  have := E.V.pos
  have := E.long
  nlinarith [E.H.long]

def next : Frame where
  T := E.H.m*E.V.N
  initial := A.initial.trans E.growth.le
  b := E.P.s
  order := E.P.order
  F a x w := if a ≤ k then A.F a x (E.more x w) else w
  cont a x := by
    by_cases h : a ≤ k
    · simp only [ite_eq_left h]
      exact (A.cont a x).comp
        ((E.P.cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const)
    simp only [ite_eq_right h]
    exact continuous_id
  per a x := by
    have hv := period_mul E.V.per
      (show (E.V.N:ℤ) ∣ (↑(E.H.m*E.V.N):ℤ) by exact_mod_cast dvd_mul_left E.V.N E.H.m) x
    have ha := period_mul (A.per a)
      (show (A.T:ℤ) ∣ (↑(E.H.m*E.V.N):ℤ) by exact_mod_cast E.divN) x
    funext w
    simp only [more,hv,E.H.per x,ha]
  rotates x w := by
    simp only [Nat.zero_le,↓reduceIte,more,E.P.right,mul_assoc,A.rotates]

theorem step (x : ℤ) (w : Spin) {a : ℕ} (ha : a ≤ k) :
    E.next.F a x w = A.F a x (E.more x w) := by simp [next,ha]

end Extension

end Katznelson.Tower
end
