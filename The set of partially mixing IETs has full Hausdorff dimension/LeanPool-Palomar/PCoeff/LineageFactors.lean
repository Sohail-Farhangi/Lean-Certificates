module

public import PCoeff.LineageChain
public import PMix.Displaced
public import PMix.ChainFactors
public import PMix.DenseColumn
public import PMix.RegularErgodic

/-! # Separated factors in any positive refinement chain -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Tower
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


theorem displaced {ε t : ℝ} (he : 0 < ε) {p : ℕ}
    (hf : Cascade.fault (height A h ω) ε t p) (d : ℕ) :
    ∃ I, ε / D.B ^ d < Rounding.error (t * (P.clock (p+d) I : ℝ)) := by
  have hb := D.two
  by_contra! hall
  refine (Lineage.backward (η:=ε) (L:=d) (N:=p+d) P.regular (by omega) (by omega) ?_) hf
  let y := t • height A h ω (p+d)
  intro hh
  let z := integerRow fun I ↦ round (y I)
  apply (hh z ⟨_,rfl⟩).not_ge
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro I
  have hi := hall I
  rw [P.clock_eq,Rounding.error] at hi
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
  exact hi

theorem clock_high (p : ℕ) (I : Fin (n+2)) :
    (P.clock p I:ℝ) ≤ total (height A h ω p) := by
  rw [P.clock_eq]
  exact single_le_sum (f:=height A h ω p)
    (fun i _ ↦ (P.regular.at_height p).nonneg i) (mem_univ I)

include P in
theorem total_one (p : ℕ) : 1 ≤ total (height A h ω p) :=
  (show (1:ℝ) ≤ P.clock p 0 by exact_mod_cast P.parts.pos p 0).trans (P.clock_high p 0)

theorem weight_lower (p k : ℕ) (I J : Fin (n+2)) :
    δ / D.B^k ≤ P.clock p I / (P.clock (p+k) J:ℝ) := by
  have hp := P.regular.at_height p
  have hq := P.regular.at_height (p+k)
  have hd := P.regular.rich.pos
  have hb := D.two
  have ht := (Stretch.words P.regular.rich.adm D.stretch
    (Window.segment ω p k)).grows _ hp.nonneg
  rw [seg_len,← height_add] at ht
  have hu := (P.clock_high (p+k) J).trans ht
  have hpos : (0:ℝ) < P.clock (p+k) J := by exact_mod_cast P.parts.pos _ _
  rw [div_le_div_iff₀ (by positivity) hpos,P.clock_eq p]
  apply (mul_le_mul_of_nonneg_left hu hd.le).trans
  rw [mul_left_comm,mul_comm (D.B^k)]
  exact mul_le_mul_of_nonneg_right (hp.spread I) (by positivity)

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Tower
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


set_option maxHeartbeats 600000 in
theorem strict {ε t : ℝ} {d : ℕ} (hc : P.parts.Common d R₀.first) (he : 0 < ε)
    {p q : ℕ} (hpq : p ≤ q) (h₀ : q = p+(d+2)) (hf : Cascade.fault (height A h ω) ε t p)
    (J : Fin (n+2)) :
    ((P.parts.tile hpq J).stack (P.parts.pos q J)).Separated t (ε / D.B ^ d) (δ / D.B ^ (d+2)) := by
  subst q
  obtain ⟨I,hi⟩ := P.displaced he hf d
  obtain ⟨u,hu,hv⟩ := P.parts.repeated P.full hc p I J
  rw [Nat.add_assoc] at hu hv
  refine P.parts.split_stack hpq hu hv (by have := P.parts.pos (p+d) I; omega)
    (P.weight_lower p (d+2) R₀.first J) ?_
  rw [Nat.cast_add,add_sub_cancel_left]
  exact hi.le

theorem factors {ε : ℝ} (he : 0 < ε) (p : ℕ) :
    ∃ K : ℕ, ∃ τ b : ℝ, ∀ t : ℝ, Factors (P.parts.rows p t)
      (Cascade.fault (height A h ω) ε t) p K t τ b := by
  obtain ⟨d,hc⟩ := P.common
  have hb := D.two
  have hd := P.regular.rich.pos
  refine ⟨d+2,ε / D.B ^ d,δ / D.B ^ (d+2),?_⟩
  intro t
  refine ⟨by omega,by positivity,by positivity,?_⟩
  intro s hs q hq J
  exact ⟨_,P.parts.row_factor hs hq t J,fun h hf ↦ P.strict hc he hq h hf J⟩

theorem row_cap (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q ≥ p, Sampling.Capped (fun t ↦ P.parts.rows p t q)
      (total (height A h ω q)) K := by
  have hd := P.regular.rich.pos
  have ht := (P.regular.at_height p).pos
  refine ⟨total (height A h ω p)/δ,by positivity,?_⟩
  intro q _
  apply P.parts.capped (P.clock_high q)
  intro J I
  have hs := P.regular.at_height q
  have hm := hs.spread J
  change (P.clock p I:ℝ) / P.clock q J ≤ _
  rw [P.clock_eq q]
  have hpos := hs.pos
  conv_rhs => rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc,← mul_inv,← div_eq_mul_inv]
  exact div_le_div₀ ht.le (P.clock_high p I) (mul_pos hd hpos) hm

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree MeasureTheory Set Filter
open scoped Matrix
namespace PMix.Lineage.Stage

variable {n : ℕ} {R₀ : Docket n} {h g x : Row (n+2)} {δ σ C : ℝ}
  (U : Stage R₀ x h σ) (V : Stage R₀ x g σ) {S : Set ℝ}

theorem floor_meas {i k} (hk : k < (itinerary U.word i).length) :
    MeasurableSet (U.floorSet i k) := by
  obtain ⟨a,ha⟩ := U.path.level_interval R₀.valid U.cut hk
  rw [floorSet,ha]
  exact measurableSet_Ico

theorem floor_invariant (hx : Normalized x)
    (hm : MeasurableSet S) (hi : exchange R₀.π (R₀.strip x) ⁻¹' S = S)
    {i k} (hk : k < (itinerary U.word i).length) :
    μ.real (U.floorSet i 0 ∩ S) = μ.real (U.floorSet i k ∩ S) := by
  have h₀ := itinerary_pos U.word i
  refine invariant_cell (exchange_preserves R₀.π (R₀.norm hx)) hm hi k (U.floor_meas h₀)
    (U.floor_meas hk) ?_ ((U.mass hx h₀).trans (U.mass hx hk).symm)
  rw [floorSet,level_zero,← R₀.label]
  exact mapsTo_image _ _

theorem dense_column (hx : Normalized x) (hm : MeasurableSet S)
    (hi : exchange R₀.π (R₀.strip x) ⁻¹' S = S) (hS : 0 < μ.real S) :
    ∃ j, ∀ m < (itinerary U.word j).length,
      (μ.real S / 2) * U.width j ≤ μ.real (U.floorSet j m ∩ S) := by
  let P := U.tiles (c := 1) hx univ (fun i k hk ↦ by
    rw [one_mul,inter_univ,U.mass hx hk])
  obtain ⟨a,ha⟩ := P.some_dense hS
  change U.Floors at a
  change (μ.real S / 2) * μ.real (U.floorSet a.1 a.2) ≤
    μ.real (U.floorSet a.1 a.2 ∩ S) at ha
  rw [U.mass hx a.2.isLt,← U.floor_invariant hx hm hi a.2.isLt] at ha
  refine ⟨a.1,?_⟩
  intro m hm'
  rw [← U.floor_invariant hx hm hi hm']
  exact ha

theorem invariant_tiles (hx : Normalized x) (hd : Direction δ h) (hg : Direction δ g)
    (hδ : 0 < δ) (hs : 0 < σ) (hC : 0 < C) (hup : total g ≤ C * total h)
    (hf : U.Refines V) (hm : MeasurableSet S) (hi : exchange R₀.π (R₀.strip x) ⁻¹' S = S)
    (hS : 0 < μ.real S) :
    Nonempty (Tiles S (μ.real S / 2 * (δ * σ / C)) (total U.width)) := by
  obtain ⟨j,hj⟩ := V.dense_column hx hm hi hS
  refine ⟨U.tiles hx S ?_⟩
  intro i k hk
  obtain ⟨m,hm',hl⟩ := U.has_piece V hf i j k hk
  rw [mul_assoc]
  apply le_trans _ ((hj m hm').trans (measureReal_mono (inter_subset_inter hl (Subset.refl _))))
  exact mul_le_mul_of_nonneg_left (U.inside_size V hx hd hg hδ hs hC hup i j) (by positivity)

end PMix.Lineage.Stage
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree MeasureTheory Set Filter
open scoped Matrix
namespace PMix.Lineage

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem Chain.ergodic (P : Chain R₀ x D δ σ h ω) :
    Ergodic (exchange R₀.π (R₀.strip x)) μ := by
  have ht := exchange_preserves R₀.π (R₀.norm P.norm)
  refine ⟨ht,PreErgodic.of_preimage_eq ht.quasiMeasurePreserving ?_⟩
  intro S hm hi
  rw [eventuallyEmptyOrUniv_iff']
  by_cases hz : μ.real S = 0
  · left
    simpa using (measureReal_eq_zero_iff (measure_ne_top μ S)).mp hz
  right
  have hs := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  have hb := D.two
  have hd := P.regular.rich.pos
  have hw := P.positive
  let c := μ.real S / 2 * (δ * σ / D.B)
  have hc : 0 < c := by unfold c; positivity
  have he (b : ℕ) : Nonempty (Tiles S c (P.mesh b)) := by
    have h₁ := P.regular.at_height b
    refine (P.level b).invariant_tiles (P.level (b+1)) P.norm h₁ (P.regular.at_height _)
      hd hw (by positivity) ?_ (P.refine_next b) hm hi hs
    rw [height_add]
    simpa [Window.segment,word,multiply] using (D.stretch (ω b)).grows _ h₁.nonneg
  have hl := tiles_lower (s := fun _ ↦ S) hc (fun _ ↦ hm) P.mesh_zero he hm.compl
  have ha : μ.real Sᶜ = 0 := by
    simp only [compl_inter_self,measureReal_empty,liminf_const] at hl
    exact le_antisymm (nonpos_of_mul_nonpos_right hl hc) measureReal_nonneg
  simpa using (measureReal_eq_zero_iff (measure_ne_top μ Sᶜ)).mp ha

end PMix.Lineage
end
