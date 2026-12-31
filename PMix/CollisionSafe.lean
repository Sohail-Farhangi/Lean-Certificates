module

public import PMix.CollisionJoint
public import PMix.CollisionBudget

/-! # Half the pairs have clear headroom and a small integrated error -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

def cost (E : Set C.Points) (L : ℝ) :=
  bill (fun t ↦ ⇑(C.V.together.move t)) (C.clash E) (2*L)

def safe (E : Set C.Points) (L k : ℝ) :=
  {p : C.Pair | p.1 ∉ C.collar L ∧ p.2 ∉ C.collar L ∧ C.cost E L p < k}

theorem safe_mass [IsProbabilityMeasure ν] [Countable K] [IsProbabilityMeasure C.area]
    {L k : ℝ} (hL : 0 < L) (hl : ∀ i, 16*L ≤ B.r i) (hk : 0 < k)
    (hf : ν.map Prod.fst = C.area) (hs : ν.map Prod.snd = C.area)
    (hv : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    {E : Set C.Points} (hm : MeasurableSet E)
    (hsmall : ν.real (C.clash E) * (2*L) ≤ k/4) :
    1/2 ≤ ν.real (C.safe E L k) := by
  let D := {p | k ≤ C.cost E L p}
  have hh := C.clash_meas hm
  have hD : MeasurableSet D := measurableSet_le measurable_const
    (bill_meas (T := fun t ↦ ⇑(C.V.together.move t)) C.pair_joint hh _)
  have hd : ν.real D ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ hk
    rw [← mul_div_assoc,mul_one]
    exact (budget (T := fun t ↦ ⇑(C.V.together.move t))
      C.pair_joint hv hh (by positivity : 0 < 2*L) hk).trans hsmall
  let F : Set C.Pair := Prod.fst ⁻¹' C.collar L
  let G : Set C.Pair := Prod.snd ⁻¹' C.collar L
  have hmF : MeasurableSet F := (C.collar_meas _).preimage measurable_fst
  have hmG : MeasurableSet G := (C.collar_meas _).preimage measurable_snd
  have h₁ : ν.real F ≤ 1/8 := by
    rw [show F = Prod.fst ⁻¹' C.collar L from rfl,
      (show MeasurePreserving Prod.fst ν C.area from ⟨measurable_fst,hf⟩).measureReal_preimage
        (C.collar_meas L).nullMeasurableSet]
    exact C.collar_bound hL hl C.v_area
  have h₂ : ν.real G ≤ 1/8 := by
    rw [show G = Prod.snd ⁻¹' C.collar L from rfl,
      (show MeasurePreserving Prod.snd ν C.area from ⟨measurable_snd,hs⟩).measureReal_preimage
        (C.collar_meas L).nullMeasurableSet]
    exact C.collar_bound hL hl C.v_area
  have he : C.safe E L k = (F ∪ G ∪ D)ᶜ := by
    ext p
    simp [safe,F,G,D,and_assoc]
  rw [he,measureReal_compl ((hmF.union hmG).union hD),probReal_univ]
  linarith [measureReal_union_le (μ := ν) F G,measureReal_union_le (μ := ν) (F ∪ G) D]

end PMix.Sectors.Board.Rows
