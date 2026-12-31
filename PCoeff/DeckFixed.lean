module

public import PCoeff.DeckPacket

/-! # Absorbing any fixed finite packet into a constant -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Packet

theorem fixed (G : Gauge α) (F : Packet α ι n) :
    ∃ C : ℝ, 0 < C ∧ F.Cheap G C := by
  let B (i : ι) := max (G.roof n (F.word i))
    (log (F.law.free i / G.wt G.b (F.word i)))
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ B ⟨F.law.period,Finset.mem_univ _⟩
  let C := max 1 (B a)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,hc,fun i ↦ ?_⟩
  have hi : B i ≤ C := (ha i (Finset.mem_univ _)).trans (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  exact ⟨(div_le_iff₀ (G.wt_pos _ _)).mp ((log_le_iff_le_exp (div_pos
    (F.law.pos _) (G.wt_pos _ _))).mp h₂),
    h₁.trans (le_mul_of_one_le_right hc.le (by exact_mod_cast F.pos))⟩

end Packet

end Deck

end PMix.Fixed
