module

public import PMix.AtlasRoute
public import PMix.StageAttains

/-! # From the selected alphabet to the true first-return towers -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix Set
open scoped Matrix
namespace PMix.Reversal.Atlas

variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) (b : ℕ)

def tail := U.family.S.code (fun j ↦ ω (b+j))

theorem tail_mem : U.tail ω b ∈ U.family.S.base := U.family.S.code_mem_base _

theorem tail_norm : Normalized (U.tail ω b) :=
  ⟨fun i ↦ U.family.H.positive.trans_le (U.family.H.inside _ (U.tail_mem ω b) i),
    (U.family.H.simple (U.tail_mem ω b)).2⟩

theorem route_parameter :
    U.family.parameter ω = project (product ℝ (U.route ω b)) (U.tail ω b) := by
  let F := U.family
  have he := F.S.code_shift F.diam F.hM F.ha ω b
  have hs := U.tail_mem ω b
  change F.S.code ω = F.S.act (word ω b) (U.tail ω b) at he
  rw [F.H.act_eq_closed _ (subset_closure hs)] at he
  change project F.initial (F.S.code ω) = _
  rw [he,(F.H.cols_word _).compose (F.H.simple hs),U.route_matrix]
  rfl

def stage : Stage (U.family.parameter ω)
    (height U.family.A U.family.initialHeight ω b) U.family.δ := by
  let t := U.tail ω b
  let r := (mass (product ℝ (U.route ω b)) t)⁻¹
  have ht : Normalized t := U.tail_norm ω b
  have hr : 0 < r := inv_pos.mpr ((U.route_walk ω b).mass_pos ht)
  refine ⟨U.route ω b,r • t,U.route_walk ω b,?_,U.route_height ω b,?_⟩
  · have hw := (U.route_walk ω b).project_widths ht
    rw [U.route_parameter ω b]
    exact hw
  intro i
  have hi : U.family.δ ≤ t i := U.family.H.inside _ (U.tail_mem ω b) i
  rw [total_smul,show total t = 1 from ht.2,mul_one,mul_comm,Pi.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hi hr.le

end PMix.Reversal.Atlas

namespace PMix.Reversal

theorem regular_attains {n : ℕ} {x : Row (n+2)} (hx : x ∈ regularParameters n) :
    ∃ c : ℝ, 0 < c ∧ AttainsNear (exchange (evenOrder n) x) c := by
  obtain ⟨U,δ,D,ω,hw,rfl⟩ := hx
  exact stage_attains hw (U.family.normalized ω) U.family.H.positive (U.stage ω)

end PMix.Reversal
