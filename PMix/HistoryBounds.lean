module

public import PMix.HistoryStep

/-! # Uniform contraction along a marked path -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) {δ : ℝ} {D : Settings U.family.A}

theorem shrink_bounds (reg : Regular D δ U.family.initialHeight ω) (b h : ℕ) :
    U.shrinkAt ω b h ∈ Icc (D.B ^ h)⁻¹ ((2:ℝ)^h)⁻¹ := by
  have hb : 0 < U.scaleAt ω b := (reg.at_height b).pos
  have hs : 0 < U.scaleAt ω (b+h) := (reg.at_height _).pos
  have hg : 2^h * U.scaleAt ω b ≤ U.scaleAt ω (b+h) := by
    rw [scaleAt,scaleAt,roofAt,roofAt,height_add]
    simpa only [seg_len] using height_growth reg.rich (reg.at_height b) (segment ω b h)
  have ht := Stretch.words reg.rich.adm D.stretch (segment ω b h)
  rw [seg_len] at ht
  have hh : U.scaleAt ω (b+h) ≤ D.B^h * U.scaleAt ω b := by
    rw [scaleAt,scaleAt,roofAt,roofAt,height_add]
    exact ht.grows _ (reg.at_height b).nonneg
  rw [shrinkAt,mem_Icc,le_div_iff₀ hs,div_le_iff₀ hs,
    inv_mul_le_iff₀ ht.pos,le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2^h)]
  exact ⟨hh,hg⟩

end PMix.Reversal.Atlas
