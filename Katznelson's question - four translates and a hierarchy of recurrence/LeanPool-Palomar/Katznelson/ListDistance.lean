module
public import Katznelson.ListMachine

/-! One and the same permutation works for every common lower circuit. The exceptional set may vary with that circuit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {t : ℕ}

namespace Mesh

variable (M : Mesh t)

variable (L : Lower) {U U' : Upper t} {x y : M.Draw}

theorem early_bound (h : M.Aligned U.u U.v U'.u U'.v x y)
    (a : Bool) {i j : ℕ} (hi : i < t) (hj : j < q i) :
    dist (M.early L U x a i j) (M.early L U' y a i j) ≤
      share (share (M.r/2) i) j := by
  apply le_of_lt
  apply M.targets i hi j hj
  simp only [feed,dite_eq_left hi,dite_eq_left hj]
  exact h _

theorem row_bound (h : M.Aligned U.u U.v U'.u U'.v x y)
    (a : Bool) {i : ℕ} (hi : i < t) :
    dist (M.line L U x a i) (M.line L U' y a i) ≤ share (M.r/2) i := by
  rw [line,line,FiniteRotation.spin_right]
  exact (chain_dist _ _ _ (share (share (M.r/2) i)) (fun _ hj =>
    M.early_bound L h a hi hj)).trans (cap (by have := M.hr; unfold share; positivity) _)

theorem out_bound (h : M.Aligned U.u U.v U'.u U'.v x y) (s : Axle) :
    dist (M.machine L U x s) (M.machine L U' y s) < M.r := by
  have hc : dist (chain t (M.line L U x s.1)) (chain t (M.line L U' y s.1)) ≤ M.r/2 :=
    (chain_dist _ _ _ (share (M.r/2)) (fun _ hi => M.row_bound L h _ hi)).trans
      (cap (by have := M.hr; positivity) _)
  unfold machine
  refine (mul_dist _ _ _ _).trans_lt ?_
  have hm := (h (Sum.inl s)).trans_le M.scale
  split
  · rw [dist_self]
    linarith [M.hr]
  linarith

theorem pair_all (U U' : Upper t) :
    ∃ σ : Equiv.Perm M.Draw, ∀ L : Lower, Often (costAt t M.α) (fun x =>
       ∀ s, label (M.machine L U x s) = label (M.machine L U' (σ x) s)) := by
  obtain ⟨σ,hσ⟩ := M.align U.u U.v U'.u U'.v
  refine ⟨σ,fun L => M.all_labels (M.flexible L U) (u:=U.u) (v:=U.v)
    (u':=U'.u) (v':=U'.v) hσ ?_⟩
  exact fun _ _ h => M.out_bound L (U:=U) (U':=U') h

end Mesh

end Katznelson.Refresh
end
