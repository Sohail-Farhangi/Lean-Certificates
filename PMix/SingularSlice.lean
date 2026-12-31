module

public import PMix.PastAverage
public import PMix.GraphSingular
public import PMix.PositiveSlice

/-! # From the averaged past law to a bound on singular mass

Retain just the two old coordinates and one real displacement. We can use
Portmanteau directly on a compact subset of the exceptional old Borel set,
times the closed condition that displacement be at least ε. All discarded
old mass is uniformly controlled because the past laws have the very same
old marginal. No such claim is made for the pre-limit graph measures.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace PMix

variable {X : Type*} [MeasurableSpace X]
abbrev OldSquare := ℝ × ℝ
abbrev PastState := (ℝ × ℝ) × ℝ

/-- Data already after the first extraction. -/
structure PastCoupling (m : Measure X) (ρ : CouplingSpace) (d : ℕ → X → ℝ) where
  θ : ProbabilityMeasure (X × OldSquare)
  src : MeasurePreserving Prod.fst (θ : Measure (X × OldSquare)) m
  old : MeasurePreserving Prod.snd (θ : Measure (X × OldSquare)) (ρ : Measure OldSquare)
  measurable : ∀ a, Measurable (d a)

variable {m : Measure X} {ρ : CouplingSpace} {d : ℕ → X → ℝ}

namespace PastCoupling
variable (L : PastCoupling m ρ d)

def component (Z : Set OldSquare) : Measure X :=
  ((L.θ : Measure (X × OldSquare)).restrict (Prod.snd ⁻¹' Z)).map Prod.fst

theorem component_apply (Z : Set OldSquare) {B : Set X} (hB : MeasurableSet B) :
    L.component Z B = (L.θ : Measure (X × OldSquare)) (Prod.fst ⁻¹' B ∩ Prod.snd ⁻¹' Z) := by
  rw [component, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (hB.preimage measurable_fst)]

theorem component_le (Z : Set OldSquare) : L.component Z ≤ m := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [L.component_apply Z hB]
  exact (measure_mono inter_subset_left).trans_eq (L.src.measure_preimage hB.nullMeasurableSet)

theorem component_mass {Z : Set OldSquare} (hz : MeasurableSet Z) :
    (L.component Z).real univ = (ρ : Measure OldSquare).real Z := by
  rw [measureReal_def, L.component_apply Z MeasurableSet.univ, preimage_univ, univ_inter,
    L.old.measure_preimage hz.nullMeasurableSet]
  rfl

def laws (a : ℕ) : ProbabilityMeasure PastState :=
  L.θ.map fun z ↦ (z.2, d a z.1)

theorem laws_apply (a : ℕ) {C : Set PastState} (hc : MeasurableSet C) :
    (L.laws a : Measure PastState) C =
      (L.θ : Measure (X × OldSquare)) {z | (z.2,d a z.1) ∈ C} :=
  Measure.map_apply (measurable_snd.prodMk ((L.measurable a).comp measurable_fst)) hc

/-- The only conditional-product implication needed here: off the geometric
diagonal, the averaged old projection is absolutely continuous. -/
def Recovers : Prop :=
  ∃ P : ProbabilityMeasure PastState, PastLimit L.laws P ∧
    ∀ Z : Set OldSquare, MeasurableSet Z → (μ.prod μ) Z = 0 →
      (P : Measure PastState) (Z ×ˢ Ioi 0) = 0

theorem component_estimate {Z K : Set OldSquare} (hz : MeasurableSet Z) (hk : IsCompact K)
    (ε : ℝ) (a : ℕ) :
    (L.component Z).real {x | ε ≤ d a x} ≤
      (L.laws a : Measure PastState).real (K ×ˢ Ici ε) +
        (ρ : Measure OldSquare).real (Z \ K) := by
  have h : Prod.fst ⁻¹' {x | ε ≤ d a x} ∩ Prod.snd ⁻¹' Z ⊆
      {z : X × OldSquare | (z.2,d a z.1) ∈ K ×ˢ Ici ε} ∪ Prod.snd ⁻¹' (Z \ K) := by
    rintro z ⟨hx,hy⟩
    by_cases hc : z.2 ∈ K
    · exact .inl ⟨hc,hx⟩
    exact .inr ⟨hy,hc⟩
  have hle := (measureReal_mono (μ := (L.θ : Measure (X × OldSquare))) h).trans
    (measureReal_union_le _ _)
  rw [L.old.measureReal_preimage (hz.diff hk.measurableSet).nullMeasurableSet] at hle
  rw [measureReal_def, L.component_apply Z (measurableSet_le measurable_const (L.measurable a)),
    measureReal_def, L.laws_apply a (hk.measurableSet.prod measurableSet_Ici)]
  exact hle

theorem singular_le [IsProbabilityMeasure m] (hr : L.Recovers) {E : Set X}
    (hE : MeasurableSet E) (he : PersistentEscape m E d) :
    singularMass ρ ≤ m.real E := by
  obtain ⟨Z,hz,hnull,hm⟩ := singularMass_set ρ
  have := isFiniteMeasure_of_le m (L.component_le Z)
  rw [← hm, ← L.component_mass hz]
  apply he.mass_bound L.measurable (L.component_le Z) hE
  intro ε δ hε hδ N
  obtain ⟨P,hP,hprod⟩ := hr
  have hd := half_pos hδ
  obtain ⟨K,hK,hc,hsmall⟩ := hz.exists_isCompact_sdiff_lt
    (measure_ne_top (ρ : Measure OldSquare) _) (ENNReal.ofReal_pos.mpr hd).ne'
  have htail : (ρ : Measure OldSquare).real (Z \ K) < δ/2 :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hsmall
  have h0 : (P : Measure PastState) (K ×ˢ Ici ε) = 0 :=
    measure_mono_null (prod_mono hK (Ici_subset_Ioi.mpr hε)) (hprod Z hz hnull)
  obtain ⟨a,ha,hb⟩ := hP.rare (hc.isClosed.prod isClosed_Ici) h0 hd N
  exact ⟨a,ha,(L.component_estimate hz hc ε a).trans_lt
    ((add_lt_add hb htail).trans_eq (add_halves δ))⟩

theorem attains_singular [IsProbabilityMeasure m] (hr : L.Recovers) {E : Set X}
    (hE : MeasurableSet E) (he : PersistentEscape m E d)
    {T : ℝ → ℝ} (hat : AttainsNear T (m.real E)) : AttainsNear T (singularMass ρ) :=
  hat.mono (L.singular_le hr hE he)

end PastCoupling
end PMix
