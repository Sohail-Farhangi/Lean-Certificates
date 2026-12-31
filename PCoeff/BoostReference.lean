module

public import PCoeff.BoostDriver
public import PMix.AffineCost

/-! # A single reference flag controls the second singular proxy -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Matrix PMix.Window PMix.Tree PMix.Wedge Finset
open scoped Matrix
namespace PMix.Fixed.Boost

variable {k : ℕ} {δ ρ : ℝ} {ι η : Type*} [Fintype ι] [Fintype η]
  {A : ι → Square k} {D : η → Square k} (P : Dictionary ι) (Q : Dictionary η)
  (hp : 0 < ρ) (hl : ρ < 1)

open Real

omit [Fintype ι] in
theorem reference (h : Wide A δ) :
    ∃ (x : Flag k δ) (C : ℝ), ∀ (w : List ι) (r : ℝ),
      second (multiply A w) ≤ exp r → increment (multiply A w) x ≤ C + r := by
  have hk := h.dim
  have : NeZero k := ⟨by omega⟩
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  obtain ⟨v,hv,_⟩ := Absolute.transverse_all (show 3 ≤ k by omega) 0
  have hh : Direction δ (1 : Row k) :=
    ⟨fun _ ↦ zero_le_one,by rw [total_one]; exact hk',fun _ ↦ by rw [total_one]; exact h.le⟩
  have hz : 0 < altitude 1 v := div_pos (norm_pos_iff.mpr hv) hh.pos
  have hv' : v ≠ 0 := fun he ↦ hv (by ext; simp [cross,he])
  let d : ℝ := k * (‖v‖ * k)
  have hd : 0 < d := by have := norm_pos_iff.mpr hv'; unfold d; positivity
  let x := lineFlag hh hz
  refine ⟨x,log (d / altitude 1 v),?_⟩
  intro w r hr
  have hm := Admissible.words h.adm w
  have hM : 0 < size (multiply A w) := by
    rw [← size_eq]
    exact (hh.image hm).pos
  have hb := (flux_upper_one hM v).trans (mul_le_mul_of_nonneg_left hr hd.le)
  change altitude (1 ᵥ* multiply A w) (v ᵥ* multiply A w) ≤ d * exp r at hb
  rw [altitude_mul hh hz hm] at hb
  change log (flux (multiply A w) (first x) (transverseRow x)) ≤ _
  apply (log_le_iff_le_exp (x.2.1.flux_pos hm)).mpr
  rw [exp_add,exp_log (div_pos hd hz),div_mul_eq_mul_div]
  exact (le_div_iff₀' hz).mpr hb

end PMix.Fixed.Boost
