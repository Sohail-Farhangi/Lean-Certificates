module
public import Katznelson.SmoothShift

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin

/-- A torus with shifts meeting *every* real subspace of the indicated
codimension, not just rational planes. The uniform margin is explicit. -/
structure OpenRotation (m d : ℕ) (δ : ℝ) where
  N : ℕ
  large : d < N
  f : (Fin N → Torus) → Spin
  cont : Continuous f
  O : Set (Fin N → Torus)
  op : IsOpen O
  hit : ∀ L : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ L) ≤ d →
    ∃ u ∈ L, dropT u ∈ O
  act : ∀ w ∈ O, ∀ x, dist (f (x+w)) (rot (root m) * f x) ≤ δ/2

/-- Torus rotations (Lemma 6.1). The tables in this proof are bounded
finite sign tables, and the error estimates are uniform also at chart changes. -/
theorem torus_rotations {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (OpenRotation m d δ) := by
  let κ := min (1/2:ℝ) (δ/4 / ((d:ℝ)+5))
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hc : ((d:ℝ)+5)*κ ≤ δ/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨O⟩ := outer_exists hm hk
  have hp := O.S.hn
  obtain ⟨p,hp'⟩ := exists_nat_gt ((d:ℝ)/O.S.ν^2)
  let n := p+d+1
  have hn : (d:ℝ) < (n:ℝ)*O.S.ν^2 :=
    (div_lt_iff₀ (by positivity)).mp (hp'.trans_le (Nat.cast_le.mpr (by unfold n; omega)))
  obtain ⟨A⟩ := stage_exists O (show 0 < n by unfold n; omega)
  obtain ⟨f,hf,h⟩ := A.smooth_shift hk hk' hn
  obtain ⟨ε,hε,hc'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (δ/4) (by positivity)
  let Good (w : Fin (A.M+n) → Torus) := ∀ x, dist (f (x+w)) (twist m 1 * f x) ≤ δ/4
  let W := ⋃ w : {w // Good w}, Metric.ball w.val ε
  refine ⟨⟨A.M+n,by unfold n; omega,f,hf,W,isOpen_iUnion fun _ => Metric.isOpen_ball,
    fun L hL => ?_,fun w hw x => ?_⟩⟩
  · obtain ⟨u,hu,he⟩ := h L hL
    exact ⟨u,hu,Set.mem_iUnion.mpr ⟨⟨dropT u,fun x => (he x).trans hc⟩,Metric.mem_ball_self hε⟩⟩
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hw
  have ha : dist (x+w) (x+v.val) < ε := by rw [dist_add_left]; exact hv
  have hb : dist (f (x+v.val)) (rot (root m) * f x) ≤ δ/4 := by
    simpa using v.property x
  exact (dist_triangle _ (f (x+v.val)) _).trans
    ((add_le_add (hc' ha).le hb).trans (by linarith))

end Katznelson.FiniteRotation
end
