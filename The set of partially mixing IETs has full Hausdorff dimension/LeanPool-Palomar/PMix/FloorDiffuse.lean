module

public import PMix.FloorLaw
public import PMix.Subgrid
public import PMix.Interior

/-! # Unconditional phase nonconcentration for each floor with its zero atom removed -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



theorem no_interior_atom (ha : a < P.clock p I) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (P.floorLaw p I a) {t} = 0 := by
  obtain ⟨c,C,hc,_,hg⟩ := P.floor_grid ha
  have hb := D.two
  have hd := D.frac
  let ε := min t (1-t)
  have he : 0 < ε := lt_min ht.1 (sub_pos.mpr ht.2)
  apply hg.singleton (Cascade.separated P.regular he p) D.rad (by positivity) hc (by positivity)
  change |t| ∈ Set.Icc ε (1-ε)
  rw [abs_of_pos ht.1]
  exact ⟨min_le_left _ _, le_sub_comm.mpr (min_le_right _ _)⟩

theorem cont_part (ha : a < P.clock p I) :
    NullSingletonClass ((P.floorLaw p I a).restrict (Set.Ioo 0 1)) := by
  constructor
  intro t
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
  · exact measure_mono_null Set.inter_subset_left (P.no_interior_atom ha ht)
  have he : {t} ∩ Set.Ioo (0:ℝ) 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (by rintro _ ⟨rfl,hh⟩; exact ht hh)
  rw [he,measure_empty]

theorem floor_diffuse (ha : a < P.clock p I) :
    Cascade.Diffuse ((P.floorLaw p I a).restrict (Set.Ioo 0 1)) (height A h ω) := by
  let := P.cont_part ha
  obtain ⟨c,C,hc,hC,hg⟩ := P.floor_grid ha
  exact Cascade.diffuse P.regular (hg.mono Measure.restrict_le_self) hc hC
    ((P.floor_support p I a).filter_mono (ae_mono Measure.restrict_le_self))

end PMix.Reversal.Chain
