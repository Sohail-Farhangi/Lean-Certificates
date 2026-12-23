module
public import Witness.Link
/-! Consistency of the limiting action, including inverses. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

open scoped Classical
def Motion (n : ZZ) (x : X) (g : ZZ) : Prop :=
  if B.regular x then ∀ᶠ j in atTop, B.Link j n x g else g = 1

theorem motion_exists (n : ZZ) (x : X) : ∃ g, B.Motion n x g := by
  by_cases h : B.regular x
  · obtain ⟨j,hj⟩ := (h n.toAdd.natAbs).exists
    unfold core at hj
    change n.toAdd.natAbs ≤ B.level j x ∧ B.level j x + n.toAdd.natAbs + 1 < C.P j at hj
    obtain ⟨g,hg⟩ := B.link_exists (n := n) (j := j) (x := x)
      (by omega) (by omega) (by omega)
    refine ⟨g,?_⟩
    rw [Motion,ite_eq_left h]
    exact (eventually_ge_atTop j).mono fun _ hk => hg.up hk
  · exact ⟨1,by simp [Motion,h]⟩

def shiftBy (n : ZZ) (x : X) := (B.motion_exists n x).choose

def move (n : ZZ) (x : X) := C.R.act (B.shiftBy n x) x

theorem realizes (n : ZZ) (x : X) : B.Motion n x (B.shiftBy n x) :=
  (B.motion_exists n x).choose_spec

variable {B} {j : ℕ} {x : X} {n n' g g' : ZZ}

theorem Motion.unique (h : B.Motion n x g) (h' : B.Motion n x g') : g = g' := by
  unfold Motion at *
  split at h <;> rename_i hx
  · rw [ite_eq_left hx] at h'
    obtain ⟨_,he,he'⟩ := (h.and h').exists
    exact he.unique he'
  · rw [ite_eq_right hx] at h'
    exact h.trans h'.symm

theorem Link.realizes (h : B.Link j n x g) (hx : B.regular x) :
    B.shiftBy n x = g := by
  apply (B.realizes n x).unique
  rw [Motion,ite_eq_left hx]
  exact (eventually_ge_atTop j).mono fun _ hk => h.up hk

theorem Motion.regular (h : B.Motion n x g) (hx : B.regular x) :
    B.regular (C.R.act g x) := by
  rw [Motion,ite_eq_left hx] at h
  intro m
  filter_upwards [hx (m+n.toAdd.natAbs),h] with j hj hg
  change m + n.toAdd.natAbs ≤ _ ∧ B.level j x + (m+n.toAdd.natAbs) + 1 < _ at hj
  change m ≤ _ ∧ _ + m + 1 < _
  have := hg.offset
  omega

theorem Link.comp (h : B.Link j n x g) (h' : B.Link j n' (C.R.act g x) g') :
    B.Link j (n'*n) x (g'*g) := by
  refine ⟨h.source,?_,?_,?_⟩
  · rw [C.R.act_mul]; exact h'.target
  · rw [C.R.act_mul,Function.comp_apply,h'.offset,h.offset]
    change _ = _ + (n'.toAdd + n.toAdd)
    omega
  · rw [C.R.act_mul,Function.comp_apply]
    have e := congrArg₂ (· * ·) h'.exact_move h.exact_move
    unfold Clock.jump at *
    rw [mul_assoc,← mul_assoc _ (atTime (C.read j (C.R.act g x))) _,inv_mul_cancel,
      one_mul] at e
    exact e

theorem Motion.comp (h : B.Motion n x g) (h' : B.Motion n' (C.R.act g x) g') :
    B.Motion (n'*n) x (g'*g) := by
  by_cases hx : B.regular x
  · have hy := h.regular hx
    rw [Motion,ite_eq_left hx] at h ⊢
    rw [Motion,ite_eq_left hy] at h'
    exact (h.and h').mono fun _ he => he.1.comp he.2
  · rw [Motion,ite_eq_right hx] at h ⊢
    subst g
    simpa [C.R.act_one,Motion,hx] using h'

variable (B)
theorem move_mul (a b : ZZ) : B.move (a*b) = B.move a ∘ B.move b := by
  funext x
  have he := (B.realizes (a*b) x).unique
    ((B.realizes b x).comp (B.realizes a (B.move b x)))
  rw [move,he,C.R.act_mul]
  rfl

theorem move_one : B.move 1 = id := by
  funext x
  have h : B.Motion 1 x 1 := by
    unfold Motion
    split
    next hx =>
      filter_upwards [hx 0] with j hj
      have ho : B.level j x + 1 < C.P j := by simpa [core] using hj
      refine ⟨ho,by simpa [C.R.act_one],?_,?_⟩
      · simp [C.R.act_one]
      · simp [Clock.jump,C.R.act_one]
    · rfl
  rw [move,(B.realizes 1 x).unique h,C.R.act_one]

end Witness.Tower.Plan
