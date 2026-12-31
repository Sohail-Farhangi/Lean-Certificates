module

public import PMix.SelectedLevels
public import PMix.RegularErgodic
public import PMix.StampClimb
public import PMix.GraphSingular

/-! # Approximating open sets using only non-bottom tower levels -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}

variable {ν τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure τ]


def aboveBase (E : Set ℝ) (q : ℕ) :=
  (P.selected E q).filter (fun b ↦ 0 < b.2)

def fromWithin (E : Set ℝ) (q : ℕ) :=
  ⋃ b ∈ P.aboveBase E q, P.slotSet q b

theorem within_meas (E : Set ℝ) (q : ℕ) : MeasurableSet (P.fromWithin E q) :=
  Finset.measurableSet_biUnion _ fun _ hb ↦
    (P.level q).floor_meas (P.sel_lt (mem_filter.mp hb).1)

theorem within_subset (E : Set ℝ) (q : ℕ) : P.fromWithin E q ⊆ E :=
  Set.iUnion₂_subset fun _ hb ↦ (mem_filter.mp (mem_sigma.mp (mem_filter.mp hb).1).2).2

theorem within_limit (ho : IsOpen E) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ q in atTop, t ∈ P.fromWithin E q ↔ t ∈ E := by
  by_cases he : t ∈ E
  · obtain ⟨ε,hε,he'⟩ := Metric.isOpen_iff.mp ho t he
    filter_upwards [P.mesh_zero.eventually (gt_mem_nhds (lt_min ht.1 hε))] with q hq
    obtain ⟨I,r,hr,hu⟩ := (P.level q).path.reach (even_valid _) (P.level q).cut
      (show t ∈ base x by rw [base,P.norm.2]; exact Set.Ioo_subset_Ico_self ht)
    have hm : 0 < r := Nat.pos_of_ne_zero (fun h ↦ by
      subst r
      exact (lt_min_iff.mp hq).1.not_ge ((P.level q).bottom_in I hu).2.le)
    have hsub : (P.level q).floorSet I r ⊆ E := by
      let Z := (P.level q).tiles P.norm E (c := 0) (fun _ _ _ ↦ by
        rw [zero_mul]; exact measureReal_nonneg)
      exact fun y hy ↦ he' ((Z.diam ⟨I,r,hr⟩ y hy t hu).trans_lt (lt_min_iff.mp hq).2)
    exact iff_of_true (Set.mem_iUnion₂.mpr ⟨⟨I,r⟩,mem_filter.mpr ⟨mem_sigma.mpr
      ⟨mem_univ I,mem_filter.mpr ⟨mem_range.mpr hr,hsub⟩⟩,hm⟩,hu⟩) he
  exact .of_forall fun q ↦ iff_of_false (fun h ↦ he (P.within_subset E q h)) he

end PMix.Reversal.Chain
