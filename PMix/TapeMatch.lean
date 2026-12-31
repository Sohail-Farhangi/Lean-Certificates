module

public import PMix.PictureMatch
public import PMix.TapeGood

/-! # Realizing a prescribed graph limit on its natural scale -/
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

variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

include A in
theorem Admitted.graph_tape (hρ : GraphLimit (exchange (evenOrder n) (U.family.parameter ω)) ρ) :
    ∃ z ∈ U.actual ω, ∃ (t : ℝ) (_ : 0 < t) (b k : ℕ → ℕ),
      Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹ * (k j : ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun j ↦ U.screen ω (b j) (k j)) atTop (𝓝 (z 0)) ∧
      (z 0).2.map Prod.snd = ρ := by
  obtain ⟨q,hq,hl⟩ := hρ
  obtain ⟨r,b,hr,hb,h⟩ := A.matching hq
  obtain ⟨z,d,hd,he⟩ := A.tape_extract b (q ∘ r)
  have hz := actual_of (b := b ∘ d) (k := q ∘ r ∘ d)
    (hb.comp hd.tendsto_atTop) (hq.comp (hr.comp hd.tendsto_atTop)) he
  obtain ⟨t,ht,l,hf,hm⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j ↦ (U.scaleAt ω (b (d j)))⁻¹ * (q (r (d j)) : ℝ)) (fun j ↦ h (d j))
  have hs : Tendsto (fun j ↦ U.screen ω (b (d j)) (q (r (d j)))) atTop (𝓝 (z 0)) := by
    simpa only [tape,add_zero,Int.toNat_natCast,Function.comp_apply] using tendsto_pi_nhds.mp he 0
  exact ⟨z,hz,t,lt_of_lt_of_le (by norm_num) ht.1,b ∘ d ∘ l,q ∘ r ∘ d ∘ l,hm,
    hs.comp hf.tendsto_atTop,A.old_limit (b := b ∘ d) (k := q ∘ r ∘ d) hs.snd_nhds
      (hl.comp (hr.comp hd.tendsto_atTop))⟩

end PMix.Reversal.Atlas
