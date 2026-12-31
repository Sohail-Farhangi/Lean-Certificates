module

public import PMix.DepthClash

/-! # Converting a displaced layer into a pointwise lower bound on disagreement time -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

open PMix.Isolation
variable {t L ε k R a : ℝ} {i j : ℕ}

variable {E : Set (z.C A i).Points} {b : ℕ} {p : (z.C A 0).Points} {γ : ℝ}

theorem sweep_comm (p : (z.C A 0).Points) (i : ℕ) (s t : ℝ) :
    (z.C A 0).V.move t (z.sweep A i s p) = z.sweep A i s ((z.C A 0).V.move t p) := by
  simp only [sweep,← (z.C A 0).V.add,add_comm]

theorem swept_test (he : z.lower A i ⁻¹' E = z.test A b) (s : ℝ) :
    z.sweep A i s p ∈ z.clashAt A t b ↔
      ¬ ((z.C A i).V.move s (z.lower A i p) ∈ E ↔
         (z.C A i).V.move s (z.lower A i ((z.C A 0).V.move t p)) ∈ E) := by
  rw [clashAt,mem_ofPred_eq,← he,z.sweep_comm A,mem_preimage,mem_preimage,
    z.shift_at A,z.shift_at A]

theorem clash_bill (hl : 0 < L) (hp : p ∈ z.good A t L a i)
    (hg : γ < z.vgap A t i p) (hE : (z.C A i).Layer E)
    (hd : (z.C A i).Displaced E L a k γ) (he : z.lower A i ⁻¹' E = z.test A b) :
    2*k ≤ bill (z.sweep A i) (z.clashAt A t b) L p := by
  let x := z.lower A i p
  let y := z.lower A i ((z.C A 0).V.move t p)
  let C := z.C A i
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show z.gap A t i p < min L (4*a) from hp.2)
  obtain ⟨h,hu,hv,_⟩ := A.clear_of_close (z.state i) (x := x) (y := y) hp.1 h₁
  have hx := C.fits_above hu (d := 0) ⟨le_rfl,hl.le⟩
  have hy := C.fits_above hv (d := 0) ⟨le_rfl,hl.le⟩
  rw [add_zero] at hx hy
  rw [← h] at hy
  have hk := hd _ _ _ hx.1 hx.2 hy.1 hy.2 hg ((z.vgap_le A t i p).trans_lt h₂)
  apply hk.trans
  have hf : volume (Prod.mk p ⁻¹' tube (z.sweep A i) (z.clashAt A t b) L) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (show volume (Ico (0:ℝ) L) ≠ ⊤ by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    exact measure_mono fun _ h ↦ h.1
  refine measureReal_mono ?_ hf
  intro s hs
  have hs' : s ∈ Ico 0 (2*L) := ⟨hs.1.1,hs.1.2.trans (by linarith)⟩
  refine ⟨hs.1,(z.swept_test A he s).mpr ?_⟩
  rw [C.ink_at hE hu hs',C.ink_at hE hv hs',← h]
  exact hs.2

end Depth
end PMix.Reversal.Atlas
