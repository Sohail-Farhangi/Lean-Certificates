module

public import PMix.ChartFlow
public import PMix.ChartScanned

/-! # Measuring the set of changes through a rescaled scan -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

def dispute {Y : Type*} (f : Y → Y) (S : Set Y) : Set Y := {a | ¬ (a ∈ S ↔ f a ∈ S)}

theorem dispute_meas {Y : Type*} [MeasurableSpace Y] {f : Y → Y} {S : Set Y}
    (hf : Measurable f) (hs : MeasurableSet S) : MeasurableSet (dispute f S) := by
  have he : dispute f S = (S \ f ⁻¹' S) ∪ (f ⁻¹' S \ S) := by
    ext a
    simp only [dispute,mem_ofPred_eq,mem_union,Set.mem_sdiff,mem_preimage]
    tauto
  rw [he]
  exact (hs.diff (hs.preimage hf)).union ((hs.preimage hf).diff hs)

theorem scan_loss {Y : Type*} [MeasurableSpace Y] {M : Measure Y} {f : Y → Y}
    {s : Y → Plane} {g : Plane → Plane} (hs : MeasurePreserving s M
      (volume.restrict (domain w r))) (hg : Measurable g)
    {E : Set Y} {S : Set Plane} (hS : MeasurableSet S)
    (hf : MeasurePreserving f M M) (he : ∀ᵐ a ∂M, a ∈ E ↔ s a ∈ S)
    (hc : ∀ᵐ a ∂M, g (s a) = s (f a)) :
    volume.real (dispute g S ∩ domain w r) = M.real (dispute f E) := by
  have h := dispute_meas hg hS
  rw [measureReal_def,← Measure.restrict_apply h,← hs.measure_preimage h.nullMeasurableSet,
    measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [he,hc,hf.quasiMeasurePreserving.ae he] with a ha hca hfa
  simp only [mem_preimage,dispute,mem_ofPred_eq,hca,ha,hfa]

end PMix.Reversal
