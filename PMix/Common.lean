module

public import PMix.ChainParts
public import PMix.Slot

/-! # Uniformly deep bases have a common first subcolumn -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)

theorem full : P.parts.Full := by
  intro p J I
  obtain ⟨m,hm,he⟩ := (P.level p).has_piece _ (P.refine_next p) I J 0 (itinerary_pos _ _)
  exact ⟨m,mem_filter.mpr ⟨mem_range.mpr hm,he⟩⟩

theorem common : ∃ d, P.parts.Common d 0 := by
  have hδ := P.regular.rich.pos
  have hs := P.positive
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1/(σ*δ)) (by norm_num : (1:ℝ) < 2)
  refine ⟨d,?_⟩
  intro p I
  have hp := P.regular.at_height p
  have hq := P.regular.at_height (p+d)
  have hf := (P.level p).fits (P.level (p+d)) P.norm hp hq hs (by
    have hn := height_growth P.regular.rich hp (Window.segment ω p d)
    rw [seg_len,← height_add] at hn
    have hu := mul_le_mul_of_nonneg_right
      ((div_lt_iff₀ (mul_pos hs hδ)).mp hd).le hp.pos.le
    rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (mul_pos hs hδ).le)
    linarith only [hu])
  refine mem_filter.mpr ⟨mem_range.mpr (P.parts.pos _ _),?_⟩
  intro t ht
  exact ((P.level p).in_near (P.level (p+d)) hf I (itinerary_pos _ _) ht).1

end PMix.Reversal.Chain
