module
public import Katznelson.SwitchError

/-! The single-band interface obtained from the common grid. The potential charge is chosen after the table has been fixed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X Y U : Type} [AddCommGroup Y] {B : ℕ}

structure Valve (X Y : Type) where
  score : X → Y → ℝ
  beam : X → Y → Spin

structure Behaves (G : X → X → Prop) (a : U → Y) (t : ℕ) (ε η ν : ℝ)
    (V : Valve X Y) : Prop where
  range : ∀ x y, V.score x y ∈ Set.Icc (0:ℝ) 6
  wide : ∀ x x', G x x' → ∀ y, |V.score x' y - V.score x y| ≤ ε
  go : ∀ x x', G x x' → ∀ y, 1 < V.score x y → 1 < V.score x' y →
    dist (V.beam x' y) (twist t 1 * V.beam x y) ≤ η
  step : ∀ x y i, |V.score x (y+a i) - V.score x y| ≤ η
  pay : ∀ c : U → ℝ, (∀ i, |c i| ≤ 1) → ∃ h : X → Y → ℝ,
    (∀ x x', G x x' → ∀ y, |h x' y - h x y| ≤ ν) ∧
    ∀ x y i, (V.score x y < 3 ∨ V.score x (y+a i) < 3) →
      |h x (y+a i) - h x y - c i| ≤ ν

variable {m r M d A J t : ℕ} {q : Probes.Axis r m → ℕ} [∀ i, NeZero (q i)]
    {ε η ν : ℝ} [Fintype U] [DecidableEq U]

def valve (D : Reducer (Fin r) t η) (A J : ℕ) (u : Y → Grid q) (a : U → Y) :
    Valve (Grid q) Y where
  score := status A J u a
  beam x y := D.g (field A u x y)

theorem behaves (D : Reducer (Fin r) t η) (hA : 0 < A) (hJ : 0 < J)
    (hj : 1/(J:ℝ) ≤ η) (he : 0 ≤ ε) (ht : ε ≤ D.tol)
    (hsize : (4*m:ℕ)*(3/(M:ℝ))+2*d ≤ ε*A)
    {u : Y → Grid q} {a : U → Y} (hh : Heights D.s d M (4*A) (4*J) u a ν) :
    Behaves (Horiz q D.s d M) a t ε η ν (valve D A J u a) := by
  constructor
  · exact fun _ _ => status_mem
  · exact fun _ _ h => Probes.moved hA hJ he hsize h u a
  · intro x x' h y h₁ h₂
    have hx : 1 < ‖field A u x y‖ := h₁.trans_le (capped hJ)
    have hy : 1 < ‖field A u x' y‖ := h₂.trans_le (capped hJ)
    refine (D.ok 1 _ _ (norm_pos_iff.mp (zero_lt_one.trans hx))
      (norm_pos_iff.mp (zero_lt_one.trans hy)) ?_).le
    intro i
    have hb := (pi_norm_le_iff_of_nonneg he).mp (tilted hA hsize h u y) i
    exact hb.trans (ht.trans (le_mul_of_one_le_right D.pos.le hx.le))
  · exact fun x y i => (vertical_cost A u a x y hJ i).trans hj
  intro c hc
  obtain ⟨h,hh₁,hh₂⟩ := hh c hc
  refine ⟨h,hh₁,fun x y i hv => ?_⟩
  obtain ⟨hf,hg⟩ := both_active (i:=i) (x:=x) (y:=y) (a:=a) (u:=u) hA hJ hv
  exact hh₂ x y i hf hg

end Katznelson.Switches
end
