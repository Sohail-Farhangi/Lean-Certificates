module
public import Katznelson.ShearReturn

@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Function Set Filter Topology

theorem drift_steps {k : ℕ} (β : ℝ) (x : G k) {a : Stream} (ha : ∀ i : Fin k, π x i = a i)
    (n : ℕ) (i : Fin k) : π ((drift k β)^n*x) i = (step (↑β))^[n] a i := by
  induction n generalizing i with
  | zero => simpa using ha i
  | succ n ih => rw [iterate_succ_apply',pow_succ',mul_assoc,drift_one _ _ ih]

theorem impossible (s : ℕ) (α : ℝ) : ¬ PointTest (s+1) (band (s+1) α) := by
  intro h
  let a := jet s α 0
  let β : ℝ := (s+1).factorial*α
  obtain ⟨x,hx⟩ := (quotient (s+1)).surjective (fun i => a i)
  let U := {v : Torus (s+1) | ‖v (Fin.last s)‖ < (1:ℝ)/4}
  have ho : IsOpen U := isOpen_lt (continuous_apply _).norm continuous_const
  have hm : π x ∈ U := by
    rw [hx]
    change ‖jet s α 0 s‖ < (1:ℝ)/4
    rw [jet_top]
    norm_num
  obtain ⟨n,hn,_,hh⟩ := skew_point h (drift (s+1) β) x U ho hm
  change ‖π ((drift (s+1) β)^n*x) (Fin.last s)‖ < (1:ℝ)/4 at hh
  rw [drift_steps β x (a := a) (congrFun hx)] at hh
  change ‖(step (speed s α))^[n] (jet s α 0) s‖ < (1:ℝ)/4 at hh
  rw [powers _ _ _ _ le_rfl,jet_top] at hh
  exact hh.not_ge hn.2

end Katznelson.Steps.Skew
end
