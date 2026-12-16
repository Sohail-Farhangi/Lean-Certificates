module
public import Katznelson.Character
public import Katznelson.Quats

/-! A dimension-only bound for the number of coordinates required to
adjust an arbitrary rotation. This proof selects a separated list
of coordinate subgroups and then rounds in a real vector space. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

abbrev Target (d : ℕ) := Fin d → Torus
abbrev RealSpace (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def modOne (d : ℕ) : RealSpace d →+ Target d where
  toFun x i := x i
  map_zero' := funext fun i => by simp
  map_add' _ _ := funext fun i => by simp

theorem modOne_le (v : RealSpace d) : ‖modOne d v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  change ‖(v i : Torus)‖ ≤ _
  apply le_trans _ (norm_le_pi_norm v i)
  by_cases h : |v i| ≤ |(1:ℝ)| / 2
  · rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 h,Real.norm_eq_abs]
  rw [Real.norm_eq_abs]
  exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (not_le.mp h).le

theorem lift_one (u : Torus) : ∃ x : ℝ, (x : Torus) = u ∧ ‖x‖ = ‖u‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  exact ⟨x - round x,torus_sub_integer _ _,by simp [AddCircle.norm_eq]⟩

theorem lift_vec (u : Target d) : ∃ x : RealSpace d, modOne d x = u ∧ ‖x‖ ≤ ‖u‖ := by
  choose x hx hn using fun i => lift_one (u i)
  refine ⟨x,funext hx,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_⟩
  rw [hn]
  exact norm_le_pi_norm u i

theorem small_cells (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ c : Target d → Fin n, ∀ x y, c x = c y → ‖x-y‖ < δ := by
  obtain ⟨s,_,hf,hs⟩ := (isCompact_univ (X := Target d)).finite_cover_balls (half_pos hδ)
  let := hf.fintype
  have h (x : Target d) : ∃ z : s, dist x z.val < δ / 2 := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨y,hy⟩,hxy⟩
  choose w hw using h
  refine ⟨_,fun x => Fintype.equivFin s (w x),fun x y he => ?_⟩
  have he' := (Fintype.equivFin s).injective he
  rw [← dist_eq_norm]
  have hx := hw x
  rw [he'] at hx
  linarith [dist_triangle_right x y (w y).val,hw y]

end Katznelson.FiniteRotation
end
