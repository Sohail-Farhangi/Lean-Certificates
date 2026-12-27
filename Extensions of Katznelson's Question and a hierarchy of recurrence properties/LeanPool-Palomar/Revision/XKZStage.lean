module
public import Revision.XKZEdges

/-! Maintain a strict reserve below a fixed loss budget; no summation or
limit interchange is required in the finite-window induction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

structure Stage (ε : ℝ) where
  D : Finset ℤ
  q : ℤ
  pos : 0 < q
  c : ℝ
  lt : c < ε
  works : ∀ s : Finset ℤ, ∃ (F : Finset ℤ) (f : ℤ → ZMod 2),
    F ⊆ s ∧ (s.card:ℝ)-F.card ≤ c*s.card ∧ Cyclic q f ∧ Switch F D f

variable {ε : ℝ}
def start (h : 0 < ε) : Stage ε where
  D := ∅
  q := 1
  pos := one_pos
  c := 0
  lt := h
  works s := ⟨s, fun _ => 0, Subset.rfl, by simp, fun _ _ _ => rfl, by simp [Switch]⟩

theorem Stage.periodChoice (A : Stage ε) :
    ∃ p : ℤ, 0 < p ∧ A.q ∣ p ∧ ∀ a ∈ A.D, |a| < p := by
  let N := A.D.sup Int.natAbs
  have hq := A.pos
  refine ⟨((N:ℤ)+1)*A.q,by positivity,dvd_mul_left _ _,fun a ha => ?_⟩
  have hh : a.natAbs ≤ N := Finset.le_sup (f:=Int.natAbs) ha
  have e := le_mul_of_one_le_right (show 0 ≤ (N:ℤ)+1 by omega) hq
  rw [abs_lt]
  omega

theorem Stage.reserve (A : Stage ε) : ∃ L : ℕ, 0 < L ∧ A.c + 2/(L:ℝ) < ε := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2/(ε-A.c))
  have ht := sub_pos.mpr A.lt
  have hp : 0 < (L:ℝ) := (by positivity : 0 < 2/(ε-A.c)).trans hL
  have h := (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ ht).mp hL] : 2 < (ε-A.c)*L)
  exact ⟨L,by exact_mod_cast hp,by linarith⟩

end Katznelson.Correspondence.Kriz
end
