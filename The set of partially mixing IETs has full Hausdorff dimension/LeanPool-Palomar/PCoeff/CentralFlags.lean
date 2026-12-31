module

public import PCoeff.FlagEmbed

/-! # An explicit interior point of the suspension cone at a standard pair -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


def centre (a b : Fin k) : Fin k → ℝ := fun i ↦ if i = a then 1 else if i = b then -1 else 0

theorem pos_zero {a : List (Fin k)} (ha : ∀ j ∈ a, x j = 0) (hi : i ∈ a) :
    position a x i = 0 := by
  induction a with
  | nil => contradiction
  | cons j a ih =>
    rw [position]
    split
    · rfl
    rename_i h
    rw [ha j List.mem_cons_self,zero_add]
    exact ih (fun l hl ↦ ha l (List.mem_cons_of_mem _ hl)) ((List.mem_cons.mp hi).resolve_left h)

theorem off_head {a b : Fin k} {u : List (Fin k)} (hn : (a::(u++[b])).Nodup)
    (hi : i ∈ a::(u++[b])) (he : i ≠ a) (hx : ∀ j, j ≠ a → j ≠ b → x j = 0) :
    position (a::(u++[b])) x i = x a := by
  have h := List.nodup_cons.mp hn
  have hu : ∀ j ∈ u, x j = 0 := by
    intro j hj
    exact hx j (fun e ↦ h.1 (e ▸ List.mem_append_left _ hj))
      (fun e ↦ h.2.disjoint hj (e.symm ▸ List.mem_cons_self))
  rw [position,ite_eq_right he]
  rcases List.mem_append.mp ((List.mem_cons.mp hi).resolve_left he) with hi'|hi'
  · rw [position_in _ _ hi',pos_zero hu hi',add_zero]
  have hi'' := List.mem_singleton.mp hi'
  subst i
  rw [position_at _ _ (fun e ↦ h.2.disjoint e List.mem_cons_self)]
  have hz : spanLen u x = spanLen u 0 := spanLen_congr hu
  rw [hz]
  have h₀ : ∀ u : List (Fin k), spanLen u 0 = 0 := by
    intro l
    induction l with
    | nil => simp [spanLen]
    | cons j l ih => simpa [spanLen] using ih
  rw [h₀,add_zero]

end Suspend

end PMix.Fixed
