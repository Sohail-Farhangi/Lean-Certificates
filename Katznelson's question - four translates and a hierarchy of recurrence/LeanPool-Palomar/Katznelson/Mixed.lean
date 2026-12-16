module
public import Katznelson.Pinch

/-! A based two-variable family of loops. Pinching one of its circle
variables converts addition into multiplication up to homotopy. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere

variable {G : Type} [Group G] [TopologicalSpace G]

structure Mixed (G : Type) [Group G] [TopologicalSpace G] where
  val : unitInterval → Torus → Torus → G
  cont : Continuous (fun x : Params => val x.1 x.2.1 x.2.2)
  start : ∀ u v, val 0 u v = 1
  stop : ∀ u v, val 1 u v = 1
  first : ∀ t v, val t 0 v = 1
  second : ∀ t u, val t u 0 = 1

namespace Mixed
variable (L : Mixed G)

theorem respects (f g : Params → Torus) (x y : Params) (hx : Seam x y) :
    L.val x.1 (f x) (g x) = L.val y.1 (f y) (g y) := by
  by_cases h : x.1 = 0
  · rw [← hx.1,h,L.start,L.start]
  by_cases h' : x.1 = 1
  · rw [← hx.1,h',L.stop,L.stop]
  rw [show x = y from Prod.ext hx.1 (Prod.ext (hx.2.1 h') (hx.2.2 h))]

theorem vary (a b : ℝ → Params → Torus)
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b)) :
    Deform Seam (fun x => L.val x.1 (a 0 x) (b 0 x))
      (fun x => L.val x.1 (a 1 x) (b 1 x)) :=
  ⟨fun t x => L.val x.1 (a t x) (b t x),
    L.cont.comp (continuous_snd.fst.prodMk (ha.prodMk hb)),fun _ => rfl,fun _ => rfl,
    fun t => L.respects (a t) (b t)⟩

def times (j k : ℕ) (x : Params) := L.val x.1 (j • x.2.1) (k • x.2.2)

theorem same (j k : ℕ) : Deform Seam (L.times j k) (L.times j k) :=
  Deform.refl (L.cont.comp (continuous_fst.prodMk
    ((continuous_snd.fst.nsmul j).prodMk (continuous_snd.snd.nsmul k))))
    (L.respects (fun x => j • x.2.1) (fun x => k • x.2.2))

variable [IsTopologicalGroup G]

theorem add_first (j l k : ℕ) :
    Deform Seam (L.times (j+l) k) (fun x => L.times j k x * L.times l k x) := by
  let A (t : ℝ) (x : Params) := j • lhs t x.2.1
  let B (t : ℝ) (x : Params) := l • rhs t x.2.1
  let C (_ : ℝ) (x : Params) := k • x.2.2
  have hA : Continuous (Function.uncurry A) :=
    (cont_lhs continuous_fst continuous_snd.snd.fst).nsmul j
  have hB : Continuous (Function.uncurry B) :=
    (cont_rhs continuous_fst continuous_snd.snd.fst).nsmul l
  have hC : Continuous (Function.uncurry C) := continuous_snd.snd.snd.nsmul k
  have h := L.vary (fun t x => A t x + B t x) C (hA.add hB) hC
  have g := (L.vary A C hA hC).mul (L.vary B C hB hC)
  have he : (fun x => L.val x.1 (A 1 x + B 1 x) (C 1 x)) =
      (fun x => L.val x.1 (A 1 x) (C 1 x) * L.val x.1 (B 1 x) (C 1 x)) := by
    funext x
    rcases pinch x.2.1 with hx|hx <;> simp [A,B,hx,L.first]
  rw [he] at h
  unfold times
  simpa only [A,B,C,times,lhs_zero,rhs_zero,add_smul] using h.trans g.symm

theorem add_second (j l k : ℕ) :
    Deform Seam (L.times k (j+l)) (fun x => L.times k j x * L.times k l x) := by
  let A (t : ℝ) (x : Params) := j • lhs t x.2.2
  let B (t : ℝ) (x : Params) := l • rhs t x.2.2
  let C (_ : ℝ) (x : Params) := k • x.2.1
  have hA : Continuous (Function.uncurry A) :=
    (cont_lhs continuous_fst continuous_snd.snd.snd).nsmul j
  have hB : Continuous (Function.uncurry B) :=
    (cont_rhs continuous_fst continuous_snd.snd.snd).nsmul l
  have hC : Continuous (Function.uncurry C) := continuous_snd.snd.fst.nsmul k
  have h := L.vary C (fun t x => A t x + B t x) hC (hA.add hB)
  have g := (L.vary C A hC hA).mul (L.vary C B hC hB)
  have he : (fun x => L.val x.1 (C 1 x) (A 1 x + B 1 x)) =
      (fun x => L.val x.1 (C 1 x) (A 1 x) * L.val x.1 (C 1 x) (B 1 x)) := by
    funext x
    rcases pinch x.2.2 with hx|hx <;> simp [A,B,hx,L.second]
  rw [he] at h
  unfold times
  simpa only [A,B,C,times,lhs_zero,rhs_zero,add_smul] using h.trans g.symm

theorem power_first (j k : ℕ) :
    Deform Seam (L.times j k) (fun x => L.times 1 k x ^ j) := by
  induction j with
  | zero =>
    have he : (fun x => L.times 1 k x ^ 0) = L.times 0 k := by
      funext x
      simp [times,L.first]
    rw [he]
    exact L.same _ _
  | succ j ih =>
    simpa only [pow_succ] using (L.add_first j 1 k).trans (ih.mul (L.same 1 k))

theorem power_second (j k : ℕ) :
    Deform Seam (L.times j k) (fun x => L.times j 1 x ^ k) := by
  induction k with
  | zero =>
    have he : (fun x => L.times j 1 x ^ 0) = L.times j 0 := by
      funext x
      simp [times,L.second]
    rw [he]
    exact L.same _ _
  | succ k ih =>
    simpa only [pow_succ] using (L.add_second k 1 j).trans (ih.mul (L.same j 1))

theorem squared (m : ℕ) : Deform Seam (L.times m m) (L.times (m*m) 1) := by
  have h := (L.power_first m m).trans ((L.power_second 1 m).pow m)
  simp_rw [← pow_mul] at h
  exact h.trans (L.power_first (m*m) 1).symm

def skew (k : ℕ) (x : Params) := L.val x.1 (k • x.2.1) (x.2.2 - x.2.1)

omit [IsTopologicalGroup G] in
theorem unskew (k : ℕ) : Deform Seam (L.times k 1) (L.skew k) := by
  let A (t : ℝ) (x : Params) := k • lhs t x.2.1
  let B (t : ℝ) (x : Params) := x.2.2 - rhs t x.2.1
  let C (_ : ℝ) (x : Params) := x.2.2
  have hA : Continuous (Function.uncurry A) :=
    (cont_lhs continuous_fst continuous_snd.snd.fst).nsmul k
  have hC : Continuous (Function.uncurry C) := continuous_snd.snd.snd
  have hB : Continuous (Function.uncurry B) :=
    hC.sub (cont_rhs continuous_fst continuous_snd.snd.fst)
  have h := L.vary A C hA hC
  have g := L.vary A B hA hB
  have he : (fun x => L.val x.1 (A 1 x) (C 1 x)) =
      (fun x => L.val x.1 (A 1 x) (B 1 x)) := by
    funext x
    rcases pinch x.2.1 with hx|hx <;> simp [A,B,C,hx,L.first]
  rw [he] at h
  unfold times skew
  simpa only [A,B,C,lhs_zero,rhs_zero,one_smul] using h.trans g.symm

end Mixed
end Katznelson.Sphere
end
