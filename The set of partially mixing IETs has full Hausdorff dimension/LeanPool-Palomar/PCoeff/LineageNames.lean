module

public import PCoeff.LineageFactors
public import PMix.FreeCuts
public import PMix.BadBase
public import PMix.Names
public import PMix.SameFloor

/-! # No connections and stable names on floors -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy Matrix Filter
open scoped Topology


namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)

theorem link_widths {p q : ℕ} {v : List (Arrow (Fin (n+2)))}
    (he : (P.level q).word = (P.level p).word ++ v)
    (hv : Walk R₀.row v R₀.row) :
    Widths v (P.level p).width (P.level q).width := by
  let U := P.level p
  let V := P.level q
  apply hv.width_iff.mpr
  refine ⟨V.positive,?_⟩
  apply Matrix.mulVec_injective_of_isUnit (U.path.product_isUnit ℝ)
  change V.word = U.word ++ v at he
  change product ℝ U.word *ᵥ U.width = product ℝ U.word *ᵥ product ℝ v *ᵥ V.width
  rw [← (U.path.width_iff.mp U.cut).2,mulVec_mulVec,← product_append,← he]
  exact (V.path.width_iff.mp V.cut).2

theorem no_connections (p : ℕ) :
    FreeCuts R₀.row (P.level p).width := by
  refine free_of_returns ((P.level p).path.valid R₀.valid) (P.level p).positive ?_
  intro ε he
  obtain ⟨q,hq,hl⟩ := ((eventually_ge_atTop p).and
    (P.mesh_zero.eventually (gt_mem_nhds he))).exists
  obtain ⟨v,hh,hv⟩ := P.link hq
  exact ⟨v,_,hv,P.link_widths hh hv,hl⟩

end PMix.Lineage.Chain
end

section
open PMix.Rauzy PMix.Wedge PMix.Window PMix.Cuts MeasureTheory Finset
open scoped Classical
namespace PMix.Lineage.Stage

variable {n : ℕ} {R₀ : Docket n} {x g : Row (n+2)} {σ : ℝ} (U : Stage R₀ x g σ)

def slice (i : Fin (n+2)) (u : ℕ) :=
  if u < (itinerary U.word i).length then U.floorSet i u else ∅

theorem slice_upper (hx : Normalized x) (i : Fin (n+2)) (u : ℕ) :
    μ.real (U.slice i u) ≤ U.width i := by
  unfold slice
  split
  · exact (U.mass hx ‹_›).le
  rw [measureReal_empty]
  exact (U.positive i).le

theorem sliced (hx : Normalized x) {E : Set ℝ} (s : Finset ℕ)
    (h : ∀ i u, u < (itinerary U.word i).length → ∀ y ∈ U.floorSet i u,
      y ∈ E → u ∈ s) :
    μ.real E ≤ s.card * total U.width := by
  let S := fun i ↦ ⋃ u ∈ s, U.slice i u
  have he : E ≤ᵐ[μ] ⋃ i ∈ univ, S i := by
    filter_upwards [show ∀ᵐ y ∂μ, y ∈ Set.Ico (0:ℝ) 1 from ae_restrict_mem measurableSet_Ico]
      with y hy
    intro hm
    have ht : y ∈ base x := by rwa [base,hx.2]
    obtain ⟨i,u,hu,he⟩ := U.path.reach R₀.valid U.cut ht
    refine Set.mem_iUnion₂.mpr ⟨i,mem_univ _,Set.mem_iUnion₂.mpr
      ⟨u,h i u hu y he hm,?_⟩⟩
    rwa [slice,ite_eq_left hu]
  apply (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae he)).trans
  apply (measureReal_biUnion_finset_le univ S).trans
  change _ ≤ (s.card:ℝ) * ∑ i, U.width i
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ (measureReal_biUnion_finset_le s (U.slice i)).trans ?_
  simpa using sum_le_sum (s:=s) fun u _ ↦ U.slice_upper hx i u

abbrev time (i : Fin (n+2)) := (itinerary U.word i).length

theorem transfer (hx : Normalized x) {f : ℝ → ℝ} {q : ℕ}
    (hc : Cuts.Clock R₀.row U.width U.time (exchange R₀.π (R₀.strip x)) f)
    (hf : FreeCuts R₀.row U.width)
    (hs : ∀ i j, U.time i + U.time j ≤ q) (J : Fin (n+2)) :
    μ.real (failAt (exchange R₀.π (R₀.strip x)) f (U.time J)) ≤
      2 * ((Cuts.Clock.bad R₀.row U.width U.time (exchange R₀.π (R₀.strip x)) f q).card:ℝ) * total U.width := by
  let S := Cuts.Clock.bad R₀.row U.width U.time (exchange R₀.π (R₀.strip x)) f q
  let V := S ∪ S.image (fun a ↦ a - U.time J)
  have hh : (V.card:ℝ) ≤ 2 * (S.card:ℝ) := by
    have hb : V.card ≤ S.card + S.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    rw [two_mul]
    exact_mod_cast hb
  refine (U.sliced hx V ?_).trans (mul_le_mul_of_nonneg_right hh
    (sum_nonneg fun i _ ↦ (U.positive i).le))
  rintro i u hu _ ⟨t,ht,rfl⟩ hy
  rw [R₀.label] at hy
  have hr := U.path.valid R₀.valid
  have ht' := piece_subset_base hr.1 (fun j ↦ (hr.2.2 j).1) U.positive i ht
  have he := hc.error_point hf ht' J ((Nat.add_lt_add_right hu _).trans_le (hs i J)) hy
  exact mem_union.mpr (he.imp_right fun hh ↦ mem_image.mpr ⟨_,hh,Nat.add_sub_cancel _ _⟩)

end PMix.Lineage.Stage
end

section
open PMix.Rauzy PMix.Wedge PMix.Window PMix.Cuts MeasureTheory Finset
open scoped Classical
namespace PMix.Lineage.Stage

variable {n : ℕ} {R₀ : Docket n} {x g : Row (n+2)} {σ : ℝ} (U : Stage R₀ x g σ)

def Names (f : ℝ → ℝ) :=
  ∀ i u, u < U.time i → ∀ y ∈ U.floorSet i u, ∀ z ∈ U.floorSet i u, f y = f z

theorem name_clock {f : ℝ → ℝ} (h : U.Names f) :
    Cuts.Clock R₀.row U.width U.time (exchange R₀.π (R₀.strip x)) f := by
  rw [← R₀.label]
  refine ⟨U.path.valid R₀.valid,U.positive,itinerary_pos _,?_,?_⟩
  · exact fun _ _ hu ↦ (U.path.excursion R₀.valid U.cut hu).arrival
  exact fun i t ht u hu a ha ↦ h i a ha _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩

theorem inside_unit (hx : Normalized x) (y : ℝ)
    (hy : Cuts.Clock.Inside R₀.row U.width U.time (exchange R₀.π (R₀.strip x)) y) :
    y ∈ Set.Ico (0:ℝ) 1 := by
  rw [← R₀.label] at hy
  obtain ⟨i,t,ht,a,_,rfl⟩ := hy
  have he := U.path.level_base R₀.valid U.cut i a
  rw [base,hx.2] at he
  exact he ⟨t,ht,rfl⟩

theorem gap {D : ℕ} (h : ∀ i, D ≤ U.time i) :
    Gap (exchange R₀.π (R₀.strip x)) (base U.width) D := by
  rw [← R₀.label]
  intro t ht m hm hl
  obtain ⟨i,hi⟩ := (U.path.valid R₀.valid).top_cover ht
  exact (U.path.tower R₀.valid U.cut hi).1.2.2.2.2 m hm (hl.trans_le (h i))

theorem bottom_only {i u} (hu : u < U.time i) {t : ℝ}
    (ht : t ∈ U.floorSet i u) (hb : t ∈ base U.width) : u = 0 := by
  obtain ⟨t,ht,rfl⟩ := ht
  exact Nat.eq_zero_of_not_pos fun hh ↦
    (U.path.tower R₀.valid U.cut ht).1.2.2.2.2 u hh hu hb

theorem bottom_in (i : Fin (n+2)) : U.floorSet i 0 ⊆ base U.width := by
  have hp := U.path.valid R₀.valid
  rw [floorSet,level_zero]
  exact piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) U.positive i

end PMix.Lineage.Stage
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Cuts
open MeasureTheory Filter
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



theorem same (hp : p ≤ q) (hu : u < P.clock q J) {y z : ℝ}
    (hy : y ∈ (P.level q).floorSet J u) (hz : z ∈ (P.level q).floorSet J u) :
    ∃ I a, a < P.clock p I ∧ y ∈ (P.level p).floorSet I a ∧
      z ∈ (P.level p).floorSet I a := by
  obtain ⟨w,L,hw,ht,_,hs⟩ := P.parts.span p q hp J u hu
  have ha : u-w < P.parts.h p L := by omega
  have hh := hs _ ha
  rw [Nat.add_sub_of_le hw] at hh
  exact ⟨L,u-w,ha,hh hy,hh hz⟩

theorem later_names (hp : p ≤ q) {f : ℝ → ℝ} (hf : (P.level p).Names f) :
    (P.level q).Names f := by
  intro J u hu y hy z hz
  obtain ⟨I,a,ha,hy,hz⟩ := P.same hp hu hy hz
  exact hf I a ha y hy z hz

theorem start_name (ha : a < P.clock p I) :
    (P.level p).Names (((P.level p).floorSet I a).indicator (fun _ ↦ (1:ℝ))) := by
  intro J u hu y hy z hz
  by_cases h : (J,u) = (I,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [Set.indicator_of_mem hy,Set.indicator_of_mem hz]
  have hd := (P.level p).path.level_disjoint R₀.valid (P.level p).cut hu ha h
  have h₁ := Set.disjoint_left.mp hd hy
  have h₂ := Set.disjoint_left.mp hd hz
  exact (Set.indicator_of_notMem h₁ _).trans (Set.indicator_of_notMem h₂ _).symm

end PMix.Lineage.Chain
end
