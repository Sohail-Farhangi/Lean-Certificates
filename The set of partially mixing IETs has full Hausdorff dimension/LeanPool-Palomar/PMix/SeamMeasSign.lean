module

public import PMix.SeamBorel

/-! # Measurability of the horizontal seams -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
variable (B : Board e n)

theorem msigned (h g : Fin n → ℝ) (he : ∀ i, h i + g i = B.extent i) :
    Measurable (B.signed h g he) :=
  (measurable_subtype_coe.fst.prodMk (measurable_subtype_coe.snd.sub
    ((measurable_of_countable h).comp measurable_subtype_coe.fst))).subtype_mk

theorem mwest : Measurable B.west :=
  ((Measurable.ite (measurableSet_lt measurable_subtype_coe.snd measurable_const)
    ((measurable_of_countable (fun i : Fin n ↦ i-1)).comp measurable_subtype_coe.fst)
    ((measurable_of_countable (fun i : Fin n ↦ i+1)).comp measurable_subtype_coe.fst)).prodMk
      measurable_subtype_coe.snd).subtype_mk

omit [NeZero n] in
theorem signed_std (h g : Fin n → ℝ) : StandardBorelSpace (SignedStrip h g) := by
  have hm : MeasurableSet {z : Fin n × ℝ | z.2 ∈ Ico (-h z.1) (g z.1)} :=
    (measurableSet_le ((measurable_of_countable h).comp measurable_fst).neg measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_of_countable g).comp measurable_fst))
  exact hm.standardBorel

end Board
end PMix.Sectors
