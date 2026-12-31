module

public import PMix.OffsetHorizontal
public import PMix.OffsetCells

/-! # Turning occurrence geometry into the integral comparison

The input here consists of vertical pushforwards for retained occurrences,
the pointwise horizontal comparison, and the large-time displacement estimate
on the intermediate chart. No integral inequality on a whole overlap is assumed.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
namespace PMix.Offset

variable {P : Constants} {S r w B : ℝ} {U : ℕ → ℝ} {C : Column P S r}
  {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {F : Set X}
  {d : ℕ → X → ℝ} {g : ℕ → Fin P.d → ℝ × ℝ → ℝ}

def Pieces.retain (G : Pieces C B w m F) (hs : 0 < S) (hw : 0 ≤ w) (hb : |B| ≤ P.ε)
    (hU : ∀ k, 0 < U k) (hd : ∀ k, Measurable (d k)) (hd' : ∀ k x, d k x ∈ Icc 0 P.D)
    (hg : ∀ k i, Measurable (g k i)) (hg' : ∀ k i y, g k i y ∈ Icc 0 P.D)
    (hdisp : ∀ᶠ k in atTop, P.R ≤ U k * |B| → P.κ ≤
      ∑ i, ∫ z in Ioo 0 (C.height i), ∫ ξ in Ioo 0 (C.width i), g k i (z,ξ))
    (hcmp : ∀ᶠ k in atTop, ∀ i, ∀ᵐ x ∂G.part i, ∀ᵐ ξ ∂volume.restrict (Ioo 0 (C.width i)),
      g k i (G.coord i x,ξ) ≤ d k x + 2 / U k) :
    Retained P S r B w U (fun k ↦ ∫ x in F, d k x ∂m) := by
  let f := fun k i ↦ horizontal (C.width i) (g k i)
  have hfm := fun k i ↦ horizontal_measurable (hg k i) (C.width i)
  have hfb := fun k i ↦ horizontal_bound (C.width_pos i) (hg k i) (hg' k i)
  refine ⟨C, fun k i ↦ ∫ z in Ioo 0 (C.height i), f k i z,
    fun k i ↦ ∫ z in window (C.height i) B, f k i z, ?_, ?_, ?_, ?_⟩
  · exact fun k i ↦ integral_nonneg fun z ↦ (hfb k i z).1
  · intro k i
    have hB : |B| ≤ C.height i := hb.trans ((P.eps_height.le.trans
      (half_le_self P.low.le)).trans (C.height_low i))
    apply window_loss hB _ (fun z _ ↦ (hfb k i z).2)
    refine Integrable.of_bound (hfm k i).aestronglyMeasurable P.D (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfb k i z).1]
    exact (hfb k i z).2
  · filter_upwards [hdisp] with k hk
    intro hR
    apply (hk hR).trans_eq
    exact Finset.sum_congr rfl fun i _ ↦
      (horizontal_integral (C.width_pos i) (g k i) (C.height i)).symm
  · filter_upwards [hcmp] with k hk
    have hi : IntegrableOn (d k) F m := by
      refine Integrable.of_bound (hd k).aestronglyMeasurable P.D (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (hd' k x).1]
      exact (hd' k x).2
    exact G.integral hs hw hb hi (fun x ↦ (hd' k x).1) (hfm k) (hfb k)
      (div_nonneg (by norm_num) (hU k).le) (fun i ↦ (hk i).mono fun _ hx ↦
        horizontal_le (C.width_pos i) (hg k i) (hg' k i) hx)

end PMix.Offset
