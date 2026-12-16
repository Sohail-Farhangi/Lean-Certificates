module
public import Katznelson.Signed

/-! A pair of alternating local charts makes a finite cyclic word
slow. Different charts are allowed to choose different labels. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

variable {b Q : ℕ} {δ : ℝ}

def weave (A : Blender Bool b δ) (f : ZMod Q → Spin) (x : ℝ) :=
  A.g (wt x) (fun i => f (slot x i))

theorem shift_weave (A : Blender Bool b δ) (f : ZMod Q → Spin)
    {x y : ℝ} (a : ℤ) (b' : ℤ) (ha : |y-x-a| ≤ 1/8)
    (hc : 8*|y-x-a| ≤ A.tol)
    (hf : ∀ i, dist (f (i+a)) (twist A.s b' * f i) ≤ A.tol) :
    dist (weave A f y) (twist b b' * weave A f x) ≤ δ := by
  refine A.ok _ _ _ _ _ (wt_peak _) (wt_peak _)
    (fun i => (wt_change _ _ _ _).trans hc) ?_
  intro i hx hy
  rw [slot_change hx hy ha,Int.cast_add]
  exact hf _

theorem whole_turn (A : Blender Bool b δ) (f : ZMod Q → Spin) (x : ℝ) :
    weave A f (x+Q) = weave A f x := by
  have he (i : Bool) : slot (x+Q) i = slot x i + (Q:ℤ) := by
    unfold slot
    rw [add_sub_right_comm,round_add_natCast]
  have h (i : Bool) : wt (x+Q) i = wt x i := by
    rw [wt,wt,he,Int.cast_add,Int.cast_natCast,
      show x+(Q:ℝ)-bias i-((slot x i:ℝ)+Q) = x-bias i-slot x i by ring]
  unfold weave
  rw [funext h]
  congr 1
  funext i
  simp [he]

theorem shifted_turn (A : Blender Bool b δ) {f : ZMod Q → Spin} (x : ℝ)
    (a : ℤ) (hf : ∀ i, dist (f (i+a)) (rot (root A.s) * f i) < A.tol) :
    dist (weave A f (x+a)) (rot (root b)*weave A f x) ≤ δ := by
  rw [← twist_one]
  apply shift_weave _ _ a
  · simp
  · simpa using A.pos.le
  simpa using fun i => (hf i).le

theorem weave_slow (A : Blender Bool b δ) (f : ZMod Q → Spin) {x y : ℝ}
    (he : |y-x| ≤ min (1/8) (A.tol/8)) :
    dist (weave A f y) (weave A f x) ≤ δ := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  have ht := A.pos
  have h := shift_weave A f (x := x) (y := y) 0 0
    (by simpa using h₁) (by simp; linarith) (by simp; linarith)
  simpa using h

end Katznelson.Tower
end
