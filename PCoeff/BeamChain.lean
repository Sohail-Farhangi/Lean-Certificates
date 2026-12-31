module

public import PCoeff.BeamSame

/-! # A finite chain of equally spaced horizontal comparisons -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

namespace Beam
variable {W : Axes μ} {a b d h g : ℝ} {m n : ℕ} {p : X}


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem chain (hp : p ∉ spoiled W d h n) (hm : m ≤ n) :
    W.H.move (m*d) p ∈ miss W g h ↔ p ∈ miss W g h := by
  induction m with
  | zero => simp only [Nat.cast_zero,zero_mul,W.H.zero]
  | succ m ih =>
    have hc : W.H.move (m*d) p ∉ clash W d h := fun hn ↦ hp
      (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr hm,hn⟩)
    rw [Nat.cast_succ,add_mul,one_mul,W.H.add,same hc,ih (by omega)]

theorem line (W : Axes μ) (d h t : ℝ) (n : ℕ) :
    μ.real (spoiled W d h n) ≤ n * (2 * error W d t) := by
  refine (measureReal_biUnion_finset_le _ (fun j : ℕ ↦ W.H.move (j*d) ⁻¹' clash W d h)).trans ?_
  have he (j : ℕ) : μ.real (W.H.move (j*d) ⁻¹' clash W d h) ≤ 2 * error W d t := by
    rw [(W.hor _).measureReal_preimage (clash_meas W _ _).nullMeasurableSet]
    exact control' W d h t
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.range n) (fun j _ ↦ he j)

end Beam
end Defect
end PMix.Fixed
