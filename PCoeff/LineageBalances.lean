module

public import PCoeff.LineageOldLaw
public import PMix.LawBalance
public import PMix.LawSections
public import PMix.LawProduct

/-! # Balance and product comparison on copies -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}

variable {ν τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure τ]


def Balanced (ν : Measure ℝ) : Prop :=
  ∀ q J a, a+1 < P.clock q J →
    ν ((P.level q).floorSet J a) = ν ((P.level q).floorSet J (a+1))

theorem invariant_law (hn : ν ≪ μ) (hb : P.Balanced ν) :
    MeasurePreserving (exchange R₀.π (R₀.strip x)) ν ν := by
  have ht := exchange_preserves R₀.π (R₀.norm P.norm)
  have hm := hn.map ht.measurable
  rw [ht.map_eq] at hm
  refine ⟨ht.measurable,P.ext_levels hm hn ?_⟩
  rintro q J (_|r) hr he
  · exact False.elim (lt_irrefl _ hr)
  rw [Measure.map_apply ht.measurable ((P.level q).floor_meas he),← hb q J r he]
  apply measure_congr
  have ha : ∀ᵐ t ∂ν, t ∈ Set.Ico (0:ℝ) 1 := hn.ae_le (ae_restrict_mem measurableSet_Ico)
  filter_upwards [ha] with t ht'
  have hc := (P.level q).climb_floor_iff (m := 1) (a := r) (i := J) P.norm ht'
  rw [Nat.add_comm 1 r] at hc
  exact propext hc

theorem proportional (hn : ν ≪ μ) (hb : P.Balanced ν) :
    ν = ν Set.univ • μ := by
  obtain ⟨c,hc⟩ := P.ergodic.eq_smul_of_absolutelyContinuous (P.invariant_law hn hb) hn
  rw [hc]
  simp

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}

open PMix.Variation
variable {R : Measure Plane} [IsFiniteMeasure R]


def RectBalance (R : Measure Plane) : Prop :=
  ∀ q I a, a < P.clock q I → ∀ s J r, r+1 < P.clock s J →
    R ((P.level q).floorSet I a ×ˢ (P.level s).floorSet J r) =
      R ((P.level q).floorSet I a ×ˢ (P.level s).floorSet J (r+1))

theorem rect_on_levels (hn : R.map Prod.snd ≪ μ) (hb : P.RectBalance R)
    (ha : a < P.clock q I) (hm : MeasurableSet B) :
    R ((P.level q).floorSet I a ×ˢ B) =
      R.map Prod.fst ((P.level q).floorSet I a) * μ B := by
  let E := (P.level q).floorSet I a
  let ν := (R.restrict (Prod.fst ⁻¹' E)).map Prod.snd
  have hr : ν ≪ μ := (Measure.absolutelyContinuous_of_le
    (Measure.map_mono Measure.restrict_le_self measurable_snd)).trans hn
  have hv (G : Set ℝ) (hg : MeasurableSet G) : ν G = R (E ×ˢ G) := by
    unfold ν
    rw [Measure.map_apply measurable_snd hg,
      Measure.restrict_apply (hg.preimage measurable_snd),Set.inter_comm]
    rfl
  have hc : P.Balanced ν := by
    intro s J r he
    rw [hv _ ((P.level s).floor_meas (Nat.lt_of_succ_lt he)),hv _ ((P.level s).floor_meas he)]
    exact hb q I a ha s J r he
  have hν : ν Set.univ = R.map Prod.fst E := by
    unfold ν
    rw [Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ,
      Measure.restrict_apply_univ,Measure.map_apply measurable_fst ((P.level q).floor_meas ha)]
  have he := congrArg (fun m : Measure ℝ ↦ m B) (P.proportional hr hc)
  change ν B = (ν Set.univ • μ) B at he
  rw [hv _ hm,hν,Measure.smul_apply] at he
  exact he

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}

open PMix.Variation
variable {R : Measure Plane} [IsFiniteMeasure R]


theorem factorization (hf : R.map Prod.fst ≪ μ) (hs : R.map Prod.snd ≪ μ)
    (hb : P.RectBalance R) : R = (R.map Prod.fst).prod μ := by
  symm
  apply Measure.prod_eq
  intro E B he hm
  let ν := (R.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  have hr : ν ≪ μ := (Measure.absolutelyContinuous_of_le
    (Measure.map_mono Measure.restrict_le_self measurable_fst)).trans hf
  have hv (G : Set ℝ) (hg : MeasurableSet G) : ν G = R (G ×ˢ B) := by
    unfold ν
    rw [Measure.map_apply measurable_fst hg,Measure.restrict_apply (hg.preimage measurable_fst)]
    rfl
  have : IsFiniteMeasure (μ B • R.map Prod.fst) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  have hc : ν = μ B • R.map Prod.fst := by
    apply P.ext_levels hr (hf.smul_left (μ B))
    intro q I a _ ha
    rw [hv _ ((P.level q).floor_meas ha),Measure.smul_apply,smul_eq_mul,mul_comm]
    exact P.rect_on_levels hs hb ha hm
  rw [← hv E he,hc,Measure.smul_apply,smul_eq_mul,mul_comm]

end PMix.Lineage.Chain
end
