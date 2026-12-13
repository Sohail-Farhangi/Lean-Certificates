module

public import Szemeredi.AppendixShape
public import Szemeredi.AppendixMask
public import Szemeredi.ArrayRealization
public import Szemeredi.Support

/-! # Transfer of support for the enlarged limits of the vertex model -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasurableSpace Filter Szemeredi.Seeds
open Szemeredi.Graph (Face opposite)
namespace Szemeredi.Simplex

section
variable {J Y I : Type} [PartialOrder J] [Fintype J] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Fintype I] {ρ ω : ProbabilityMeasure (Szemeredi.Graph.Cell J Y)}

theorem hierarchy_support (h : Szemeredi.Graph.Hierarchy ρ ω)
    (j : I → J) (D : I → Set Y) (hd : ∀ i, MeasurableSet (D i)) :
    0 < (ω : Measure (Szemeredi.Graph.Cell J Y)) (⋂ i, {x | x (j i) ∈ D i}) →
    0 < (ρ : Measure (Szemeredi.Graph.Cell J Y)) (⋂ i, {x | x (j i) ∈ D i}) := by
  obtain ⟨Ω,m₀,m,α,β,f,hm,hc,hi,he,hf,hα,hβ⟩ := h.realization
  have hm' : MeasurableSet (⋂ i, {x : Szemeredi.Graph.Cell J Y | x (j i) ∈ D i}) :=
    MeasurableSet.iInter fun i => measurable_pi_apply _ (hd i)
  rw [← hα.measure_preimage hm'.nullMeasurableSet,← hβ.measure_preimage hm'.nullMeasurableSet,
    preimage_iInter]
  exact transfer_support m hc hm hi (fun i => Iic (j i)) (fun _ => he _)
    _ (fun i => hf _ (hd i))
end

variable {k : ℕ} {I : Type} (L : Lists I (Cube k)) (p : Ultrafilter I)
    (ν : I → ProbabilityMeasure (Cube k))

theorem moving_support
    (hr : L.Hierarchy (hierarchy k) p)
    (hν : ∀ i s D, MeasurableSet[localField (factor k) (off i)] D →
      (ν s : Measure _) D = uniforms k D)
    (A : Fin (k+1) → Set L.Space)
    (hA : ∀ i, MeasurableSet[L.node (hierarchy k) (opposite i)] (A i)) :
    0 < (L.movingLaw ν p : Measure _) (⋂ i, A i) →
    0 < (L.law (refLaw k) p : Measure _) (⋂ i, A i) := by
  let S := hierarchy k
  let z (x : L.Space) (u : Face (k+1)) := L.pad (S.observations u) x
  let ρ := L.law (refLaw k) p
  let ω := L.movingLaw ν p
  have hz : Measurable z := Measurable.of_eval fun _ => (L.continuous_pad _).measurable
  have hp (μ : ProbabilityMeasure L.Space) :
      MeasurePreserving z (μ : Measure L.Space) (μ.map z : Measure _) := ⟨hz,rfl⟩
  have hh : Szemeredi.Graph.Hierarchy (ρ.map z) (ω.map z) := by
    refine Szemeredi.Graph.hierarchy_map (hp ρ) (hp ω) (M := L.node S)
      (fun _ => L.comap_pad _) (node_mono L) (fun j => ?_) (fun j => ?_)
    · specialize hr j
      rw [lower_field] at hr
      exact hr
    apply L.moving_pad_agree S ν p j
    intro s D hD
    obtain ⟨i,hi⟩ := le_opposite j
    have hD' := field_mono hi D hD
    rw [field_opposite] at hD'
    exact hν i s D hD'
  have hE (i) : ∃ D : Set L.Space, MeasurableSet D ∧
      (fun x => z x (opposite i)) ⁻¹' D = A i := by
    refine measurableSet_comap.mp ?_
    change MeasurableSet[(inferInstance : MeasurableSpace L.Space).comap (L.pad
      (S.observations (opposite i)))] (A i)
    rw [L.comap_pad]
    exact hA i
  choose D hD he using hE
  have hm : MeasurableSet (⋂ i, {x : Szemeredi.Graph.Cell (Face (k+1)) L.Space | x (opposite i) ∈ D i}) :=
    MeasurableSet.iInter fun i => measurable_pi_apply _ (hD i)
  have hc (μ : ProbabilityMeasure L.Space) :
      (μ.map z : Measure (Szemeredi.Graph.Cell (Face (k+1)) L.Space))
        (⋂ i, {x | x (opposite i) ∈ D i}) =
      (μ : Measure _) (⋂ i, A i) := by
    rw [← (hp μ).measure_preimage hm.nullMeasurableSet,preimage_iInter]
    exact congrArg _ (iInter_congr he)
  have ha := hierarchy_support hh opposite D hD
  rw [hc,hc] at ha
  exact ha

end Szemeredi.Simplex
