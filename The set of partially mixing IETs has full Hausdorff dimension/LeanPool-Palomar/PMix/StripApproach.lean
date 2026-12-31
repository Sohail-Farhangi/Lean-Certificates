module

public import PMix.StripTint

/-! # Approach of finite cutoff tests at points away from boundary lines -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Reversal.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


theorem tint_sequence {z : ℕ → Graph} (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 q))
    (hx : q.1.1 ∉ (A.layout u).field) (hy : q.2.1 ∉ (A.layout u).field)
    (hp : 0 < q.1.2) (ha : q.1.2 ≠ α) (hc : q.1.2 ≠ β) :
    Tendsto (fun j ↦ tintNow U ω I K N α β (b j) (z j)) atTop
      (𝓝 (tintLimit u I K N α β q)) := by
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.layout u).board.w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (fun j ↦ U.rAt ω (b j) K) atTop (𝓝 (u.val.1.2 K)) :=
    tendsto_pi_nhds.mp hb.fst_nhds.snd_nhds K
  have ht : Tendsto (fun j ↦ sampleY (U.scaleAt ω (b j)) (z j).1)
      atTop (𝓝 q.1.2) := by
    simp only [sampleY,rankAt,div_eq_inv_mul]
    exact lower_tendsto (A.scale_top.comp hbig) hz.fst_nhds.snd_nhds hp
  have hd : Tendsto (fun j ↦ displacement (z j)) atTop (𝓝 (displacement q)) :=
    hz.snd_nhds.sub hz.fst_nhds
  have hs : Tendsto (fun j ↦ shade N α β (U.rAt ω (b j) K) (displacement (z j)))
      atTop (𝓝 (shade N α β (u.val.1.2 K) (displacement q))) :=
    (shade_cont N).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hr.prodMk_nhds hd)))
  have hf := fixed_piece (A.Frame u) hw hz.fst_nhds.fst_nhds hx I
  have hg := fixed_piece (A.Frame u) hw hz.snd_nhds.fst_nhds hy K
  have hl := fixed_Ico tendsto_const_nhds tendsto_const_nhds ht ha hc
  unfold tintLimit tinted
  split
  · rename_i h
    refine hs.congr' ?_
    filter_upwards [hf,hg,hl] with j hj hk hm
    exact (ite_eq_left (show _ ∧ _ ∧ _ from
      ⟨hj.mpr h.1,hk.mpr h.2.1,hm.mpr h.2.2⟩)).symm
  rename_i h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hf,hg,hl] with j hj hk hm
  unfold tintNow tinted
  exact (ite_eq_right (fun he ↦ h ⟨hj.mp he.1,hk.mp he.2.1,hm.mp he.2.2⟩)).symm

end Admitted
end PMix.Reversal.Atlas
