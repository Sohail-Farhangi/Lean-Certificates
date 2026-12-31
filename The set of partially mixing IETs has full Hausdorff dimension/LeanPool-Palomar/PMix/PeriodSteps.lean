module

public import PMix.PeriodOrbit

/-! # Summing a common pair of integer return counts -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory

namespace Period
variable {ι : Type*} [Fintype ι]

variable {X : Type*} {r v : ι → ℝ}

theorem powers {E : Equiv.Perm X} {f g : X → ℝ}
    (h : ∀ p, ∃ c, f (E p) - f p = coord r c ∧ g (E p) - g p = coord v c)
    (p : X) (i : ℤ) :
    ∃ c, f ((E^i) p) - f p = coord r c ∧ g ((E^i) p) - g p = coord v c := by
  induction i using RoofMap.intSteps with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    obtain ⟨d,hd,hd'⟩ := h ((E^j) p)
    rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]
    exact ⟨d+c,by rw [map_add,← hd,← hc,sub_add_sub_cancel],
      by rw [map_add,← hd',← hc',sub_add_sub_cancel]⟩
  | pred j ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    obtain ⟨d,hd,hd'⟩ := h ((E^(j-1)) p)
    have he : E ((E^(j-1)) p) = (E^j) p := by
      rw [← show (E ^ (1:ℤ)) * (E^(j-1)) = E^j by rw [← zpow_add,add_sub_cancel],
        zpow_one]
      rfl
    rw [he] at hd hd'
    exact ⟨c-d,by rw [map_sub,← hd,← hc]; ring,
      by rw [map_sub,← hd',← hc']; ring⟩

end Period
end PMix.Sectors
