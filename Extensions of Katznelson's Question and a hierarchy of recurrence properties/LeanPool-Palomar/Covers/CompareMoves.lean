module
public import Covers.CommonBit

/-! Uniform comparison at every later cutoff, using finite-coordinate translations instead of radix carries. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

open Gears.UnitAt

/-- The exact methods differ from the paper. The finite moves have no rounding
error: truncating above their last active rank does not change them. The Near
bounds concern the actual time, uniformly in every starting state. -/
theorem comparisons :
    (∀ a : Jump D.P D.A, a.bit = false → ∀ n, a.l < n →
      Near B.E D.eye (3*(B.C.ε/32)) (B.labels.num a) (D.L.ray n (stroke a))) ∧
    (∀ a d : Jump D.P D.A, a.Next d → ∀ n, d.l < n →
      Near B.E D.eye (6*(B.C.ε/32)) (B.labels.num a - B.labels.num d)
        (D.L.ray n (stroke a + stroke d))) ∧
    (∀ x, dist (D.eye x) (D.eye (B.flow 1 x)) < B.C.ε) ∧
    (∀ i n, i < n → Near B.E D.eye (tol (B.C.ε/32) i) (B.labels.L i)
      (D.L.ray n (lone i))) := by
  have he : 0 < B.C.ε/32 := div_pos B.C.tol (by norm_num)
  refine ⟨?_,?_,?_,fun i n hi => Near.enlarge hi ((tape D.P D.A).bound i) (B.ok.lag i)⟩
  · intro a ha n hn
    have hh := B.ok.jump he a
    rw [sign,ite_eq_right (by simp [ha])] at hh
    exact Near.enlarge hn (stroke_bound a) hh
  · intro a d h n hn
    have hh := B.ok.comparison he h
    have heq : D.L.ray (a.l+1) (stroke a) * D.L.ray (d.l+1) (stroke d) =
        D.L.ray (d.l+1) (stroke a + stroke d) := by
      rw [D.L.ray_eq (stroke_bound a),D.L.ray_eq (stroke_bound d),D.L.ray_eq (sum_bound h)]
      exact (D.L.turn_add _ _ _).symm
    rw [show (tape D.P D.A).move a = stroke a by rfl,
      show (tape D.P D.A).move d = stroke d by rfl,heq] at hh
    exact Near.enlarge hn (sum_bound h) hh
  intro x
  rw [show (1:ℤ) = ((1:ℕ):ℤ) by rfl,B.beat_at]
  exact B.brake ⟨1,by decide⟩ x

end Katznelson.Eleven.Tempo
end
