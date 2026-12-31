module

public import PCoeff.Growth

/-! # The pressure as an infimum and along prescribed block lengths -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


open Real
variable {L H : ℕ → ℝ} {C : ℝ} (h : Bracket L H C)
include h

theorem Bracket.inf_eq : sInf ((rate H) '' Ici 1) = value L := by
  have hn : ((rate H) '' Ici 1).Nonempty := ⟨_,1,Set.self_mem_Ici,rfl⟩
  have hb : ∀ x ∈ (rate H) '' Ici 1, value L ≤ x := by
    rintro _ ⟨n,hn,rfl⟩
    exact h.upper_rate hn
  refine le_antisymm (ge_of_tendsto h.growth.2 ?_) (le_csInf hn hb)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact csInf_le ⟨_,hb⟩ ⟨n,hn,rfl⟩

theorem Bracket.multiple {q : ℕ} (hq : 0 < q) :
    Tendsto (fun n ↦ rate L (n*q)) atTop (𝓝 (value L)) :=
  h.growth.1.comp (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hq) tendsto_id)

end Pressure
end PMix.Fixed
