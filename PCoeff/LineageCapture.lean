module

public import PCoeff.LineageObserve
public import PCoeff.FabricRecode
public import PCoeff.LineageMusic
public import PCoeff.FabricTiles
public import PMix.TileVisible
public import PMix.TileCaptureLate
public import PMix.TileLate

/-! # Concentration of deep recodings of a transfer function -/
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

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


theorem visible_late {ι : Type} [Fintype ι]
    (E : ι → Set (P.rows A 0).Points) (hm : ∀ i, MeasurableSet (E i))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∃ F : ι → Set (P.rows A j).Points,
      (∀ i, MeasurableSet (F i) ∧ (P.rows A j).Layer (F i)) ∧
      ∃ Z : Set (P.rows A j).Points, (P.rows A j).area.real Z < ε ∧
        ∀ p ∉ Z, ∀ i, p ∈ F i ↔
          Route.unwrap (P.rows A 0) (P.rows A j) (P.scale j) p ∈ E i := by
  let r := ε/(2*(Fintype.card ι:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  choose V hV h using fun i ↦ P.obs_near A (hm i) hr
  filter_upwards [eventually_all.mpr h] with j hj
  let R := P.rows A j
  let C := P.rows A 0
  let π := Route.unwrap C R (P.scale j)
  let G (i : ι) := P.observation A j ⁻¹' V i
  let Z (i : ι) := (E i \ G i) ∪ (G i \ E i)
  have hG i : MeasurableSet (G i) := (hV i).preimage (P.obs_meas A j)
  have hZ i : MeasurableSet (Z i) :=
    ((hm i).diff (hG i)).union ((hG i).diff (hm i))
  refine ⟨fun i ↦ π ⁻¹' G i,fun i ↦ ⟨(hG i).preimage (Route.measurable),
    P.obs_layer A j _⟩,π ⁻¹' (⋃ i, Z i),?_,?_⟩
  · have : IsProbabilityMeasure C.area := A.probability _
    unfold π
    rw [((P.from_start A j).preserve C R).measureReal_preimage
      (MeasurableSet.iUnion hZ).nullMeasurableSet]
    have ht i : C.area.real (Z i) ≤ 2*r := by
      rw [two_mul]
      exact (measureReal_union_le _ _).trans (add_le_add (hj i).1.le (hj i).2.le)
    have hu : (⋃ i, Z i) = ⋃ i ∈ Finset.univ, Z i := by simp
    rw [hu]
    refine (measureReal_biUnion_finset_le _ _).trans_lt
      ((Finset.sum_le_sum (fun i _ ↦ ht i)).trans_lt ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hh : (2*(Fintype.card ι:ℝ)+1) * r = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [hh,hr]
  intro p hp i
  have hi : π p ∉ Z i := fun hi ↦ hp (mem_iUnion.mpr ⟨i,hi⟩)
  change π p ∈ G i ↔ π p ∈ E i
  simp only [Z,mem_union,Set.mem_sdiff] at hi
  tauto

end Path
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

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


variable {g : (P.rows A 0).Points → ℂ}

def recoded (z : ℕ → Book (n+2)) (g : (P.rows A 0).Points → ℂ) (j : ℕ) :=
  Route.recodePhase (P.rows A 0) (P.rows A j) (P.scale j) (z 0) g

theorem capture_late (hz : Tuned (z 0)) (hg : IsPhase g) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ j in atTop, (P.rows A j).Captured r η (P.recoded A z g j) := by
  obtain ⟨s,hs⟩ := phase_net hr
  let E (i : ↥s) := {p | ‖g p-i.val.val‖ < r}
  have hm i : MeasurableSet (E i) :=
    measurableSet_lt (hg.1.sub measurable_const).norm measurable_const
  filter_upwards [P.visible_late A E hm hη] with j hj
  obtain ⟨F,hf,Z,hZ,hp⟩ := hj
  let C := P.rows A 0
  let R := P.rows A j
  let π := Route.unwrap C R (P.scale j)
  have M := P.from_start A j
  exact R.capture_from (u:=g ∘ π) (fun p ↦ hg.2 _) (Route.prephase_valid (c:=P.scale j) C R hz)
    (fun _ _ hl ht ↦ M.prephase_flat C R hl ht) hs hf hZ hp

end Path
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

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


variable {g : (P.rows A 0).Points → ℂ}

theorem tile_late (hz : P.Tracks z) (hg : IsPhase g)
    (hi : Hull.Fixed (P.rows A 0).area (action (P.rows A 0).V) ((P.rows A 0).voice (z 0)) g)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∀ᶠ j in atTop, ∀ i : Fin (n+2), ∃ c : ℂ, ‖c‖ = 1 ∧ (P.rows A j).area.real
      ((P.rows A j).tile i ∩ {p | 3*r ≤ ‖P.recoded A z g j p-c‖}) < b := by
  obtain ⟨d,hd,h⟩ := weighted_phase hr hb
  filter_upwards [P.capture_late A (hz.1 0) hg hr (show 0 < d*b/2 by positivity)] with j hj
  intro i
  let R := P.rows A j
  have : IsProbabilityMeasure R.area := A.probability _
  have M := P.from_start A j
  have hu := Route.recode_unit (c:=P.scale j) (P.rows A 0) R (hz.1 0) hg
  exact R.tile_close (P.sings A hz j) hu (M.recode_fixed _ _ (P.steers A hz j) (hz.1 0) hi) hd hb hj i
    (fun hl ↦ h _ _ hl _ hu.2)

end Path
end PMix.Lineage.Atlas
end
