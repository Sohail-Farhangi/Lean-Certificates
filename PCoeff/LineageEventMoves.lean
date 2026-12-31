module

public import PCoeff.LineageEvents
public import PMix.MoveEvent
public import PMix.ApproxName
public import PMix.MoveSet

/-! # Movement on measurable probes -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


theorem move_floor_union {e : ℝ} (he : 0 < e) :
    ∃ ε > 0, ∀ p : ℕ, ∀ E : Set ℝ, E ⊆ Set.Ico 0 1 → MeasurableSet E →
      (P.level p).Names (flag E) → ∀ j : ℕ,
      e < μ.real (failAt (exchange R₀.π (R₀.strip x)) (flag E) j) →
      ∀ᶠ q : ℕ in atTop, ε < μ.real (failAt (exchange R₀.π (R₀.strip x)) (flag E) q) := by
  obtain ⟨c,C,hc,hC,hg⟩ := P.event_grid
  obtain ⟨τ,ht,hu⟩ := P.high_terminal hc hC (show 0 < e/8 by positivity)
  obtain ⟨K,hK,hk⟩ := P.clock_transfer (2*D.B)
  let k := Fintype.card (Fin (n+2))
  have hn : 0 < (k:ℝ) := by unfold k; exact_mod_cast Fintype.card_pos
  refine ⟨τ^2*(e/8)/(k*K),by positivity,?_⟩
  intro p E hs hm hf j hj
  have hv := off_zero (rep R₀.π (R₀.norm P.norm)) j (event E)
  rw [fail_cost _ _ hm] at hv
  obtain ⟨m,h₀⟩ := eventually_atTop.mp (hu p _ (hg p E hs hf) (by linarith only [hj,hv]))

  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (2*total (height A h ω (p+m))))] with q hq
  obtain ⟨N,hN,hlo,hhi⟩ := pick_scale P.regular (p+m) hq
  have h₂ := P.cost_sum ht N hm
  have h₃ := hk N q hlo hhi _ (P.later_names (show p ≤ N by omega) hf)
  rw [div_lt_iff₀ (mul_pos hn hK)]
  refine (mul_lt_mul_of_pos_left (h₀ N (by omega)) (sq_pos_of_pos ht)).trans_le
    (h₂.trans ((sum_le_sum fun J _ ↦ h₃ J).trans_eq ?_))
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold k
  ring

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical Topology
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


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

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


include P in
theorem move_set {e : ℝ} (he : 0 < e) :
    ∃ ε > 0, ∀ E : Set ℝ, MeasurableSet E → ∀ j : ℕ,
      e < μ.real (failAt (exchange R₀.π (R₀.strip x)) (flag E) j) →
      ∀ᶠ q : ℕ in atTop, ε < μ.real (failAt (exchange R₀.π (R₀.strip x)) (flag E) q) := by
  obtain ⟨ε,hε,hm⟩ := P.move_floor_union (half_pos he)
  refine ⟨ε/2,half_pos hε,?_⟩
  intro E hE j hj
  obtain ⟨p,F,hs,hF,hf,ha⟩ := P.approximate hE (lt_min (show 0 < e/4 by positivity)
    (show 0 < ε/4 by positivity))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  have ht := exchange_preserves R₀.π (R₀.norm P.norm)
  filter_upwards [hm p F hs hF hf j (by
    linarith only [hj,h₁,fail_compare ht hE hF j])] with q hq
  rw [mismatch_comm] at h₂
  linarith only [hq,h₂,fail_compare ht hF hE q]

end PMix.Lineage.Chain
end
