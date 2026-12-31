module

public import PMix.GatherCells
public import PMix.EventApprox

/-! # An upper approximation of a compact set by a tower name -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical Topology
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}



theorem approximate (he : MeasurableSet E) {e : ℝ} (h : 0 < e) :
    ∃ p : ℕ, ∃ F : Set ℝ, F ⊆ Set.Ico 0 1 ∧ MeasurableSet F ∧
      (P.level p).Names (flag F) ∧ μ.real (mismatch E F) < e := by
  have he' : ENNReal.ofReal (e/2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos h)).ne'
  obtain ⟨K,hk,hK,hsmall⟩ := he.exists_isCompact_sdiff_lt (measure_ne_top μ _) he'
  obtain ⟨U,hu,hU,_,htiny⟩ := he.exists_isOpen_sdiff_lt (measure_ne_top μ _) he'
  obtain ⟨r,hr,hrU⟩ := hK.exists_thickening_subset_open hU (hk.trans hu)
  have err {D : Set ℝ} (h' : μ D < ENNReal.ofReal (e/2)) : μ.real D < e/2 := by
    have hv := (ENNReal.toReal_lt_toReal (measure_ne_top μ D) ENNReal.ofReal_ne_top).mpr h'
    rwa [ENNReal.toReal_ofReal (half_pos h).le] at hv
  obtain ⟨p,hp⟩ := (P.mesh_zero.eventually (gt_mem_nhds hr)).exists
  refine ⟨p,P.gather p K,P.gather_inside _ _,P.gather_meas _ _,P.gather_name _ _,?_⟩

  rw [mismatch_eq]
  have hi : (E \ P.gather p K) ≤ᵐ[μ] (E \ K) := by
    filter_upwards [show ∀ᵐ t ∂μ, t ∈ Set.Ico (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ico] with t ht
    exact fun hy ↦ ⟨hy.1,fun hm ↦ hy.2 (P.gather_covers p K ⟨hm,ht⟩)⟩
  have hh : μ.real (E \ P.gather p K) ≤ μ.real (E \ K) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hi)
  have hh' : μ.real (P.gather p K \ E) ≤ μ.real (U \ E) :=
    measureReal_mono (fun _ hv ↦ ⟨hrU (P.gather_near hp K hv.1),hv.2⟩)
  exact (measureReal_union_le _ _).trans_lt ((add_lt_add (hh.trans_lt (err hsmall))
    (hh'.trans_lt (err htiny))).trans_eq (add_halves _))

end PMix.Reversal.Chain
