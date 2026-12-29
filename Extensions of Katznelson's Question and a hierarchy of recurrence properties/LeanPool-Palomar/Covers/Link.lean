module
public import Covers.Cuts

/-! The piecewise-linear interpolation. Positive weights preserve a strict inversion shared by both ends. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

abbrev Values := Index → ℝ
def lift (a : Level) (r : ℝ) : Values := fun i => r * a i

def Safe (x : Values) :=
  ∀ s : Bool, ∀ y, UnitVec y → ∃ i j, side i = s ∧ side j ≠ s ∧
    0 < atV (row i) y ∧ 0 < atV (row j) y ∧ x j < x i

theorem interp {a b : Level} (h : Bi a b) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 < u+v) : Safe (lift a u + lift b v) := by
  intro s y hy
  have hh : Crosses a b s := by cases s; exact h.2; exact h.1
  obtain ⟨i,j,hi,hj,h₁,h₂,e,f⟩ := hh y hy
  refine ⟨i,j,hi,hj,h₁,h₂,?_⟩
  have e' : (a j : ℝ) < a i := by exact_mod_cast e
  have f' : (b j : ℝ) < b i := by exact_mod_cast f
  simp only [Pi.add_apply,lift]
  rcases hu.eq_or_lt with rfl|h'
  · simp only [zero_mul,zero_add] at *
    exact mul_lt_mul_of_pos_left f' hx
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left e' h')
    (mul_le_mul_of_nonneg_left f'.le hv)

def Segments (g : ℝ → ℝ → Values) :=
  ∃ L : Set (ℝ × ℝ), L.Finite ∧ ∀ (x y : ℝ) (i : Index),
    ∃ p ∈ L, g x y i = p.1*x + p.2*y

def Link (a b : Level) :=
  ∃ g : ℝ → ℝ → Values, Continuous (uncurry g) ∧
    (∀ x, 0 ≤ x → g x 0 = lift a x) ∧ (∀ y, 0 ≤ y → g 0 y = lift b y) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x+y → Safe (g x y)) ∧ Segments g

theorem piece {a b : Level} (h : Bi a b) : Link a b := by
  refine ⟨fun x y => lift a x + lift b y,?_,?_,?_,interp h,?_⟩
  · exact continuous_pi fun _ => (continuous_fst.mul continuous_const).add
      (continuous_snd.mul continuous_const)
  · intro x _; funext i; simp [lift]
  · intro y _; funext i; simp [lift]
  exact ⟨Set.range (fun i => ((a i : ℝ),(b i : ℝ))),finite_range _,fun x y i =>
    ⟨_,⟨i,rfl⟩,by simp only [lift,Pi.add_apply];ring⟩⟩

end Katznelson.Eleven.Charts
end
