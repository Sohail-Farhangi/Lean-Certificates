module

public import PCoeff.DefectRoom
public import PMix.SeamBorel

/-! # Cyclic successors for an arbitrary pair of rows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {a b i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}


def Cyclic (A : List (Fin k)) (a b : Fin k) (f : Fin k → Fin k) :=
  f b = a ∧ ∀ i, i ≠ b → ∀ x : Fin k → ℝ, position A x (f i) = position A x i + x i

theorem cyclic_exists (hn : (a::A++[b]).Nodup) (hf : ∀ i, i ∈ a::A++[b]) :
    ∃ f : Equiv.Perm (Fin k), Cyclic (a::A++[b]) a b f := by
  have he (i : Fin k) : ∃ j : Fin k, (i = b → j = a) ∧
      (i ≠ b → ∀ x, position (a::A++[b]) x j = position (a::A++[b]) x i + x i) := by
    by_cases hi : i = b
    · exact ⟨a,fun _ ↦ rfl,fun h ↦ (h hi).elim⟩
    obtain ⟨j,hj⟩ := next_pos (u:=a::A) hn (hf i) hi
    exact ⟨j,fun h ↦ (hi h).elim,fun _ ↦ hj⟩
  choose f h₁ h₂ using he
  let x : Fin k → ℝ := fun _ ↦ 1
  let pos := position (a::A++[b]) x
  have hb : pos (f b) = 0 := by simp [pos,h₁ b rfl,position]
  have hp (i) (hi : i ≠ b) : pos (f i) = pos i + 1 := h₂ i hi x
  have ht (i) (hi : i ≠ b) : 0 < pos (f i) := by
    rw [hp _ hi]
    exact add_pos_of_nonneg_of_pos (position_nonneg _ _ (fun _ ↦ zero_lt_one)) zero_lt_one
  have hin : Function.Injective f := by
    intro i j h
    have hu := congrArg pos h
    by_cases hi : i = b
    · by_cases hj : j = b
      · exact hi.trans hj.symm
      rw [hi,hb] at hu
      exact ((ht j hj).ne hu).elim
    by_cases hj : j = b
    · rw [hj,hb] at hu
      exact ((ht i hi).ne' hu).elim
    rw [hp _ hi,hp _ hj] at hu
    have he : pos i = pos j := add_right_cancel hu
    apply piece_unique (x:=x) (t:=pos i) (fun _ ↦ zero_lt_one) _ _ (hf i) (hf j)
    · exact ⟨le_rfl,lt_add_of_pos_right _ zero_lt_one⟩
    rw [he]
    exact ⟨le_rfl,lt_add_of_pos_right _ zero_lt_one⟩
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin),h₁ b rfl,h₂⟩

end Fabric

end PMix.Fixed
