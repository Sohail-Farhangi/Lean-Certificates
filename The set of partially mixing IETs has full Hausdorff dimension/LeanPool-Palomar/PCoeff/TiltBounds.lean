module

public import PCoeff.Tail

/-! # Two-sided tilt bounds using only unweighted tail probabilities -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


theorem tilt_above (hp : p ∈ Icc G.a G.b) (hh : (G.b-G.a)/2 ≤ p-G.a)
    (E : Set (Word ι n)) (c : ℝ) :
    G.mass E p ≤ G.mass E G.b * exp ((G.b-p)*(c*n)) +
      (G.mass (G.long c n) G.b * exp ((G.b-p)*(G.cap*n)) + exp (-(n:ℝ))) := by
  have h : E ⊆ (E ∩ G.short c n) ∪ G.long c n :=
    fun w hw ↦ (le_total (G.roof n w) (c*n)).imp (fun h ↦ ⟨hw,h⟩) id
  refine (G.mass_subset hp h).trans ((G.mass_union hp _ _).trans ?_)
  refine add_le_add (G.shift hp (right_mem_Icc.mpr G.ab.le) inter_subset_left ?_)
    (G.fast_part hp hh _)
  exact fun _ hw ↦ mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr hp.2)

theorem tilt_below (hp : p ∈ Icc G.a G.b)
    (E : Set (Word ι n)) (c : ℝ) :
    (G.mass E G.b - G.mass (G.short c n) G.b) * exp ((G.b-p)*(c*n)) ≤ G.mass E p := by
  have h : E ⊆ (E ∩ G.long c n) ∪ G.short c n :=
    fun w hw ↦ (le_total (c*n) (G.roof n w)).imp (fun h ↦ ⟨hw,h⟩) id
  have hq := right_mem_Icc.mpr G.ab.le
  have h₁ := (G.mass_subset hq h).trans (G.mass_union hq _ _)
  have h₂ := G.shift hq hp (E := E ∩ G.long c n) (F := E) (L := -((G.b-p)*(c*n)))
    inter_subset_left (by
      intro w hw
      rw [← neg_mul,neg_sub]
      exact mul_le_mul_of_nonpos_left hw.2 (sub_nonpos.mpr hp.2))
  rw [exp_neg,← div_eq_mul_inv] at h₂
  exact (le_div_iff₀ (exp_pos _)).mp ((sub_le_iff_le_add.mpr h₁).trans h₂)

/-- Concentration of the additive rate, with respect to the original volume
weights. It does not concern the safe sets or tilted distributions. -/
def Typical (χ : ℝ) : Prop :=
  (∀ c, χ < c → Tendsto (fun n ↦ G.mass (G.long c n) G.b) atTop (𝓝 0)) ∧
  (∀ c, c < χ → Tendsto (fun n ↦ G.mass (G.short c n) G.b) atTop (𝓝 0))

end Gauge
end Pressure
end PMix.Fixed
