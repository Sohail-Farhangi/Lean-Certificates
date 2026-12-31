module

public import PCoeff.DeckPack
public import PCoeff.Shift

/-! # A uniform exponential bound for a cheap packet alphabet -/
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

theorem bound (F : Packet α ι n) (h : F.Cheap G C) :
    (Fintype.card ι:ℝ) ≤ exp ((G.crude+G.a*C)*n) := by
  have hs := (G.all_summable (left_mem_Icc.mpr G.ab.le) n).sum_le_tsum
    (Finset.univ.image F.word) (fun w _ ↦ (G.wt_pos _ _).le)
  rw [Finset.sum_image F.inj.injOn] at hs
  have hi (i) : exp (-(G.a*C*n)) ≤ G.wt G.a (F.word i) := by
    rw [Gauge.wt,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (h i).2 G.apos]
  have he := (Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ hi i).trans hs
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,exp_neg,← div_eq_mul_inv] at he
  have hf := G.crude_bound n
  simp only [Gauge.mass,Gauge.term,Set.indicator_univ] at hf
  have hu := (div_le_iff₀ (exp_pos _)).mp (he.trans hf)
  rw [← exp_add] at hu
  exact hu.trans_eq (by congr 1; ring)
end Packet

end Deck

end PMix.Fixed
