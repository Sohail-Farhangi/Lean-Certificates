module
public import Katznelson.GateScene

/-! One full angle in a moving segment gives a detectable sign, even when dummy ranks interrupt the mask. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

variable {K : Cut} {x u y : View} {r : Record}

def masked (K : Cut) (r : Record) (t : ℕ) :=
  r.first ≤ t ∧ t < r.last ∧ K.p t (K.k r.first) ≠ r.bit

structure Segment (K : Cut) (r : Record) (u y : View) (b : ℕ) (e : ℤ) : Prop where
  band : b < K.B r.first
  sign : e = 1 ∨ e = -1
  other : ∀ i < K.n, i ≠ r.first → QuietRow K u y r.bit i
  lateral : ∀ j < K.B r.first, j ≠ b → Still K u y r.bit r.first j
  turn : ∀ d, r.first+d < r.last →
    Close (tolerance r.first b d) (y.gate r.bit r.first b d)
      (rotated d e (u.gate r.bit r.first b d))
  vertical : ∀ t, masked K r t → (u.gate r.bit r.first b (t-r.first)).1 ≠ full →
    y.P t = u.P t ∧ y.bad t = false ∧ u.bad t = false

theorem signal {b : ℕ} {e : ℤ} (seg : Segment K r u y b e) (hr : r.last < K.n)
    (d : ℕ) (hd : r.first+d < r.last) (onFull : (u.gate r.bit r.first b d).1 = full) :
    dist (G K y r.bit) (-G K u r.bit) ≤ 1/4 := by
  have hr0 := r.lt
  have hot : Lit (u.gate r.bit r.first b) (K.n-r.first) :=
    ⟨d,by omega,onFull⟩
  have hotW : dist (W K y r.bit r.first b) (-W K u r.bit r.first b) ≤
      share (share (1/4) r.first) b := by
    apply le_trans _ (cap (by unfold share; positivity) (K.n-r.first))
    apply active (fun j => (charged r.first b j).le) (approved _ _) _ _ _ _ seg.sign
      _ _ hot
    intro i _ h
    apply seg.turn
    have hle : ¬d < i := fun hdi => h ⟨d,hdi,onFull⟩
    omega
  apply le_trans _ (cap (by norm_num) K.n)
  apply chain_reverse K.n r.first (by omega)
  intro i hi
  split
  · next he =>
    subst i
    unfold row
    rw [← neg_left,spin_right]
    apply le_trans _ (cap (by unfold share; positivity) (K.B r.first))
    apply chain_reverse _ b seg.band
    intro j hj
    split
    · next h => subst j; exact hotW
    · next h => exact small_W K (seg.lateral j hj h)
  · next h => exact small_row K (seg.other i hi h)

end Katznelson.Palette
end
