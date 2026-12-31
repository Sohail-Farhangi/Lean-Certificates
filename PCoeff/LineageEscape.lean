module

public import PCoeff.LineageRim
public import PMix.DepthBill
public import PMix.DepthPay
public import PMix.DepthEscape

/-! # Positive escape outside the increasing alignment event -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

variable {Q : Set (z.C A 0).Points} {c : ℝ}

theorem clash_lower (hq : MeasurableSet Q) (hQ : Q ⊆ (z.agree A t)ᶜ)
    (hh : c < (z.C A 0).area.real (Q ∩ z.good A t L a i))
    (hl : 0 < L) (hk : 0 < k)
    (hs : ((z.C A 0).area.prod volume).real (spill (z.sweep A i) Q L) < k*c)
    (hd : ∀ γ : ℝ, 0 < γ → ∀ᶠ b in atTop, ∃ E : Set (z.C A i).Points, (z.C A i).Layer E ∧
        (z.C A i).Displaced E L a k γ ∧ z.lower A i ⁻¹' E = z.test A b) :
    ∀ᶠ b in atTop, k*c / L ≤ (z.C A 0).area.real (Q ∩ z.clashAt A t b) := by
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  obtain ⟨γ,hγ,B,hB,hb,hc,h⟩ := rise_subset (hq.inter (z.mgood A t L a i))
    (z.mvgap A t i) (fun _ hp ↦ z.vgap_pos A hp.2 (hQ hp.1)) hh
  filter_upwards [hd γ hγ] with b hE
  obtain ⟨E,he,hD,hT⟩ := hE
  have hm := bill_bound_subset (z.msweep A i) (z.sweep_mp A i) hq hb (z.mclashAt A t b)
    (hB.trans inter_subset_left) hl (show 0 < 2*k by positivity)
    (fun p hp ↦ z.clash_bill A hl (hB hp).2 (h p hp) he hD hT)
  rw [div_le_iff₀ hl]
  linarith only [hm,hs,mul_lt_mul_of_pos_left hc hk]

end Depth
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

theorem clash_escape {Q : Set (z.C A 0).Points} {c : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ i in atTop, c ≤ (z.C A 0).area.real (Q ∩ z.clashAt A t i)) :
    ∃ ε d : ℝ, 0 < ε ∧ 0 < d ∧
      ∀ᶠ i in atTop, d ≤ (z.C A 0).area.real (Q ∩ {p | ε ≤ z.gap A t i p}) := by
  have : IsProbabilityMeasure (z.C A 0).area := A.probability _
  obtain ⟨L,hl,hb⟩ := thin_boundary n A.reg.rich.pos (half_pos hc)
  refine ⟨L,c/2,hl,half_pos hc,?_⟩
  filter_upwards [hm] with i hi
  have he : Q ∩ z.clashAt A t i ⊆ z.rimAt A i L ∪ (Q ∩ {p | L ≤ z.gap A t i p}) := by
    rintro p ⟨hp,hq⟩
    exact (z.clash_far A hq L).imp_right fun h ↦ ⟨hp,h⟩
  have hv := (hi.trans (measureReal_mono he)).trans (measureReal_union_le _ _)
  linarith only [hv,hb,z.small_rim A i hl]

theorem persistent (t : ℝ) :
    PersistentEscape (z.C A 0).area (z.agree A t) (z.gap A t) := by
  intro Q hq hQ hp
  let c := (z.C A 0).area.real Q / 3
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨L,hl,hb⟩ := thin_boundary n A.reg.rich.pos hc
  obtain ⟨a,k,ha,hk,hd⟩ := z.available A hl
  have hε : 0 < min L (4*a) := lt_min hl (by positivity)
  by_cases h : ∀ᶠ i in atTop,
      c ≤ (z.C A 0).area.real (Q ∩ {p | min L (4*a) ≤ z.gap A t i p})
  · exact ⟨_,_,hε,hc,h⟩
  obtain ⟨i,hi,hs⟩ := ((not_eventually.mp h).and_eventually
    (z.sweep_spill A hq hl (mul_pos hk hc))).exists
  have hh := z.good_large A (t := t) (a := a) (Q := Q)
    (show 3*c ≤ (z.C A 0).area.real Q by unfold c; linarith) hl hb i hi
  exact z.clash_escape A (div_pos (mul_pos hk hc) hl)
    (z.clash_lower A hq hQ hh hl hk hs (hd i))

end Depth
end PMix.Lineage.Atlas
end
