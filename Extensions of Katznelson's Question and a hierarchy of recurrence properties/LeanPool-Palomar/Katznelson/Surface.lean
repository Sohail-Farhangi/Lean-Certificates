module
public import Katznelson.Mixed

/-! A substitute for the topological degree calculation in Appendix A.
Strip off the two edges of a join chart; the resulting family is based
on both axes. Its skew version can correct a simultaneous winding
without altering the required equivariance. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere

abbrev Time := unitInterval

def clip : ℝ → Time := Set.projIcc 0 1 zero_le_one
theorem clip_cont : Continuous clip := continuous_projIcc
@[simp] theorem clip_val (x : Time) : clip x.val = x := Set.projIcc_val _ _
@[simp] theorem clip_zero : clip 0 = 0 := clip_val 0
@[simp] theorem clip_one : clip 1 = 1 := clip_val 1

def down (t : ℝ) (r : Time) := clip ((1-t)*r.val)
def up (t : ℝ) (r : Time) := clip (t+(1-t)*r.val)
@[simp] theorem down_zero (r : Time) : down 0 r = r := by simp [down]
@[simp] theorem down_one (r : Time) : down 1 r = 0 := by simp [down]
@[simp] theorem down_left (t : ℝ) : down t 0 = 0 := by simp [down]
@[simp] theorem up_zero (r : Time) : up 0 r = r := by simp [up]
@[simp] theorem up_one (r : Time) : up 1 r = 1 := by simp [up]
@[simp] theorem up_right (t : ℝ) : up t 1 = 1 := by
  simp [up]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure Surface (G : Type) [TopologicalSpace G] where
  q : Time → Torus → Torus → G
  cont : Continuous (fun x : Params => q x.1 x.2.1 x.2.2)
  left : ∀ a b d, q 0 a b = q 0 a d
  right : ∀ a b d, q 1 b a = q 1 d a

namespace Surface
variable (Q : Surface G)

omit [Group G] [IsTopologicalGroup G] in
theorem co {X : Type} [TopologicalSpace X] {t : X → Time} {u v : X → Torus}
    (ht : Continuous t) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => Q.q (t x) (u x) (v x) := Q.cont.comp (ht.prodMk (hu.prodMk hv))

def strip : Mixed G where
  val t a b := Q.q t a b * (Q.q t 0 b)⁻¹ * Q.q t 0 0 * (Q.q t a 0)⁻¹
  cont := by
    have ht : Continuous (Prod.fst : Params → Time) := continuous_fst
    exact ((Q.cont.mul (Q.co ht continuous_const continuous_snd.snd).inv).mul
      (Q.co ht continuous_const continuous_const)).mul
      (Q.co ht continuous_snd.fst continuous_const).inv
  start a b := by rw [Q.left a b 0,Q.left 0 b 0]; simp [mul_assoc]
  stop a b := by rw [Q.right b a 0,Q.right 0 a 0]; simp
  first t b := by simp
  second t a := by simp [mul_assoc]

def wind (m : ℕ) (x : Params) := Q.q x.1 (m • x.2.1) (m • x.2.2)

def sliding (m : ℕ) (t : ℝ) (x : Params) :=
  Q.wind m x * (Q.q (down t x.1) 0 (m • x.2.2))⁻¹ *
    Q.q (up t x.1) 0 0 * (Q.q (up t x.1) (m • x.2.1) 0)⁻¹

theorem sliding_cont (m : ℕ) : Continuous (Function.uncurry (Q.sliding m)) := by
  have ht : Continuous (fun x : ℝ × Params => x.2.1) := continuous_snd.fst
  have hd : Continuous (fun x : ℝ × Params => down x.1 x.2.1) := by
    unfold down
    exact clip_cont.comp (by fun_prop)
  have hu : Continuous (fun x : ℝ × Params => up x.1 x.2.1) := by
    unfold up
    exact clip_cont.comp (by fun_prop)
  have ha : Continuous (fun x : ℝ × Params => m • x.2.2.1) := continuous_snd.snd.fst.nsmul m
  have hb : Continuous (fun x : ℝ × Params => m • x.2.2.2) := continuous_snd.snd.snd.nsmul m
  exact (((Q.co ht ha hb).mul (Q.co hd continuous_const hb).inv).mul
    (Q.co hu continuous_const continuous_const)).mul (Q.co hu ha continuous_const).inv

omit [IsTopologicalGroup G] in
theorem sliding_seam (m : ℕ) (t : ℝ) (x y : Params) (h : Seam x y) :
    Q.sliding m t x = Q.sliding m t y := by
  by_cases hx : x.1 = 0
  · unfold sliding wind
    have he := h.2.1 (by rw [hx]; exact zero_ne_one)
    rw [← h.1,hx,he,down_left,Q.left _ (m • x.2.2) (m • y.2.2),
      Q.left _ (m • x.2.2) (m • y.2.2)]
  by_cases hy : x.1 = 1
  · unfold sliding wind
    rw [← h.1,hy,h.2.2 hx,up_right,Q.right _ (m • x.2.1) (m • y.2.1),
      Q.right _ (m • x.2.1) (m • y.2.1)]
  rw [show x = y from Prod.ext h.1 (Prod.ext (h.2.1 hy) (h.2.2 hx))]

theorem slide (m : ℕ) (h : Q.q 0 0 0 = 1) :
    Deform Seam (Q.strip.times m m) (Q.wind m) := by
  refine ⟨Q.sliding m,Q.sliding_cont m,?_,?_,Q.sliding_seam m⟩
  · intro x
    simp [sliding,wind,strip,Mixed.times]
  intro x
  simp only [sliding,down_one,up_one]
  rw [Q.left 0 _ 0, Q.right 0 (m • x.2.1) 0,h]
  simp

def correction (m : ℕ) := Q.strip.skew (m*m)

def balanced (m : ℕ) (x : Params) :=
  Q.wind m x * (Q.correction m x)⁻¹

theorem contract (m : ℕ) (h : Q.q 0 0 0 = 1) :
    Deform Seam (Q.balanced m) (fun _ => 1) := by
  have h₁ : Deform Seam (Q.wind m) (Q.correction m) :=
    ((Q.slide m h).symm.trans (Q.strip.squared m)).trans (Q.strip.unskew _)
  have h₂ := h₁.mul ((h₁.symm.trans h₁).inv)
  unfold balanced
  simpa using h₂

theorem balanced_seam (m : ℕ) (x y : Params) (h : Seam x y) :
    Q.balanced m x = Q.balanced m y := by
  have he : Q.wind m x = Q.wind m y := by
    unfold wind
    by_cases h₀ : x.1 = 0
    · rw [← h.1,h₀,h.2.1 (by rw [h₀]; exact zero_ne_one),Q.left _ _ (m • y.2.2)]
    by_cases h₁ : x.1 = 1
    · rw [← h.1,h₁,h.2.2 h₀,Q.right _ _ (m • y.2.1)]
    rw [show x = y from Prod.ext h.1 (Prod.ext (h.2.1 h₁) (h.2.2 h₀))]
  have hc : Q.correction m x = Q.correction m y :=
    Q.strip.respects (fun z => (m*m) • z.2.1) (fun z => z.2.2 - z.2.1) x y h
  rw [balanced,balanced,he,hc]

end Surface
end Katznelson.Sphere
end
