module

public import PMix.ProbePull
public import PMix.TileRecode

/-! # A finite family of old events can be tested simultaneously by new horizontal layers -/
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
          Return.unwrap (P.rows A 0) (P.rows A j) (P.scale j) p ∈ E i := by
  let r := ε/(2*(Fintype.card ι:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  choose V hV h using fun i ↦ P.obs_near A (hm i) hr
  filter_upwards [eventually_all.mpr h] with j hj
  let R := P.rows A j
  let C := P.rows A 0
  let π := Return.unwrap C R (P.scale j)
  let G (i : ι) := P.observation A j ⁻¹' V i
  let Z (i : ι) := (E i \ G i) ∪ (G i \ E i)
  have hG i : MeasurableSet (G i) := (hV i).preimage (P.obs_meas A j)
  have hZ i : MeasurableSet (Z i) :=
    ((hm i).diff (hG i)).union ((hG i).diff (hm i))
  refine ⟨fun i ↦ π ⁻¹' G i,fun i ↦ ⟨(hG i).preimage (Return.borel _ _ _),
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
end PMix.Reversal.Atlas
