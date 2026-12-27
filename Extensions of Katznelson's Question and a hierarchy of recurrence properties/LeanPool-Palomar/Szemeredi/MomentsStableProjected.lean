module
public import Szemeredi.MomentsConvergence
public import Szemeredi.GraphFreeze
public import Szemeredi.GraphSupply

@[expose] public section
noncomputable section
open MeasureTheory Filter Set MeasurableSpace TopologicalSpace
open scoped Topology Classical
namespace Szemeredi.Moments.Listing
open Szemeredi.Graph (Test Cell Face)


/-! ## Stable convergence with projected static observations -/

variable {I O T U Λ B : Type*} [MeasurableSpace O] [MeasurableSpace T]
  [MeasurableSpace U] [MeasurableSpace Λ] [TopologicalSpace B]
  {L : Filter I} {ρ : Measure O} [IsFiniteMeasure ρ] {π : Measure Λ} [IsFiniteMeasure π]
  {u : O → U} {a : Λ → U} {b : Λ → B} {Bs : I → O → B}

def Stable (ρ : Measure O) (π : Measure Λ) (u : O → U) (Bs : I → O → B)
    (a : Λ → U) (b : Λ → B) (L : Filter I) : Prop :=
  ∀ A : Set U, MeasurableSet A → ∀ C : Set B, IsClopen C →
    Tendsto (fun i => ρ.real {o | u o ∈ A ∧ Bs i o ∈ C}) L
      (𝓝 (π.real {z | a z ∈ A ∧ b z ∈ C}))

theorem Stable.input (h : Stable ρ π u Bs a b L) (hu : Measurable u) (ha : Measurable a)
    (η : Measure T) [IsFiniteMeasure η] {Ω : Type*} [MeasurableSpace Ω]
    {F : U × T → Ω} (hF : Measurable F)
    {A : Set Ω} (hA : MeasurableSet A) {C : Set B} (hC : IsClopen C) :
    Tendsto (fun i => (ρ.prod η).real {z | F (u z.1,z.2) ∈ A ∧ Bs i z.1 ∈ C}) L
      (𝓝 ((π.prod η).real {z | F (a z.1,z.2) ∈ A ∧ b z.1 ∈ C})) := by
  let v := Prod.map u (id : T → T)
  let w := Prod.map a (id : T → T)
  have hv := hu.prodMap (measurable_id (α := T))
  have hw := ha.prodMap (measurable_id (α := T))
  let r (i : I) := ((ρ.prod η).restrict {z | Bs i z.1 ∈ C}).map v
  let s := ((π.prod η).restrict {z | b z.1 ∈ C}).map w
  have hr (i : I) {D : Set (U × T)} (hd : MeasurableSet D) :
      (r i).real D = (ρ.prod η).real {z | (u z.1,z.2) ∈ D ∧ Bs i z.1 ∈ C} := by
    unfold r v
    rw [measureReal_def,Measure.map_apply hv hd]
    exact measureReal_restrict_apply (hd.preimage hv)
  have hs {D : Set (U × T)} (hd : MeasurableSet D) :
      s.real D = (π.prod η).real {z | (a z.1,z.2) ∈ D ∧ b z.1 ∈ C} := by
    unfold s w
    rw [measureReal_def,Measure.map_apply hw hd]
    exact measureReal_restrict_apply (hd.preimage hw)
  have th (D : Set U) (hd : MeasurableSet D) (K : Set T) (hk : MeasurableSet K) :
      Tendsto (fun i => (r i).real (D ×ˢ K)) L (𝓝 (s.real (D ×ˢ K))) := by
    simp_rw [hr _ (hd.prod hk), hs (hd.prod hk)]
    have t := (h D hd C hC).mul_const (η.real K)
    simp_rw [← measureReal_prod_prod] at t
    have h1 (i) : {z : O × T | (u z.1,z.2) ∈ D ×ˢ K ∧ Bs i z.1 ∈ C} =
        {o | u o ∈ D ∧ Bs i o ∈ C} ×ˢ K := by ext; simp; tauto
    have h2 : {z : Λ × T | (a z.1,z.2) ∈ D ×ˢ K ∧ b z.1 ∈ C} =
        {z | a z ∈ D ∧ b z ∈ C} ×ˢ K := by ext; simp; tauto
    simp_rw [h1,h2]
    exact t
  have bound (i : I) (D : Set (U × T)) (hd : MeasurableSet D) :
      (r i).real D ≤ ((ρ.prod η).map v).real D := by
    rw [hr _ hd,measureReal_def,measureReal_def,Measure.map_apply hv hd]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hx => hx.1)
  have t := Szemeredi.Graph.Freeze.rectangles bound th (hA.preimage hF)
  simp_rw [hr _ (hA.preimage hF),hs (hA.preimage hF)] at t
  exact t

end Szemeredi.Moments.Listing
