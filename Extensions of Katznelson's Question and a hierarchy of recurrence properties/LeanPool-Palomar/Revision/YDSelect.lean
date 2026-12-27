module
public import Revision.YDStrong
public import Revision.YDPick

/-! Average over base points before selecting the dilation, making the selection uniform in the integer being dilated. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open Reduction
open scoped ENNReal
variable {K : Type} [Group K] [MeasurableSpace K] {Z Y : Process}
    (a : Raw Z K) {B : Set Z.Y} {F : Set R} {V : Set K}

theorem select {κ : Type} (c : K → κ) (hc : ∀ x y, c x = c y → x * y⁻¹ ∈ V)
    (hb : MeasurableSet B) (hf : F.Finite) (hv : MeasurableSet V) (h0 : ∀ p ∈ F, p.eval 0 = 0)
    {D : Set R} {N : Set ℕ} [Fintype ↥D] [Fintype ↥N]
    (hh : ∀ d : R → κ, ∃ x ∈ D, ∃ k ∈ N, ∀ p ∈ F,
      x + scale p k ∈ D ∧ d (x+scale p k) = d x)
    {t : ℤ} {δ : ℝ≥0∞} (hd : 0 < δ) (hm : δ ≤ Z.μ (conf Z B D t)) :
    ∃ k ∈ N, δ / ((Fintype.card (↥D × ↥N):ℝ≥0∞)+1) ≤ Z.μ (good a B F V (k*t)) := by
  let W : ↥D × ↥N → Set Z.Y :=
    fun i => Z.R (i.1.val.eval t) ⁻¹' good a B F V (i.2.val*t)
  have hw : ∀ z ∈ conf Z B D t, ∃ i, z ∈ W i := by
    intro z hz
    obtain ⟨x,hx,k,hk,h⟩ := hh (fun y => c (a.c (y.eval t) z))
    exact ⟨(⟨x,hx⟩,⟨k,hk⟩),color_forces a c hc h0 hz hx h⟩
  obtain ⟨⟨x,k⟩,he⟩ := pick hd hm W hw
  exact ⟨k,k.property,he.trans_eq ((Z.mp (x.val.eval t)).measure_preimage
    (good_meas a hb hf hv _).nullMeasurableSet)⟩


end Katznelson.Lifting.Averaging.FinitePattern
end
