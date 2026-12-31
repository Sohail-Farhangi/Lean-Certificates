module

public import PCoeff.FabricTrace
public import PCoeff.LineageScans
public import PMix.ChartSlice
public import PMix.ChartScanned
public import PMix.ChartDispute
public import PMix.ChartSquare
public import PMix.ChartDominated
public import PMix.ChartGeneric

/-! # Fixed column tests and their discrepancy in planar coordinates -/
@[expose] public section
noncomputable section

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

def sliceAt (P : Rows (Fin (n+2))) (w : Row (n+2)) (i : Fin (n+2)) (y : ℝ) : Set Plane :=
  piece P.top w i ×ˢ Ico 0 y

theorem slice_meas (P : Rows (Fin (n+2))) (w : Row (n+2)) (i : Fin (n+2)) (y : ℝ) :
    MeasurableSet (sliceAt P w i y) := measurableSet_Ico.prod measurableSet_Ico

namespace Stage
variable (V : Stage R₀ x h σ) {i : Fin (n+2)} {m : ℕ}

theorem flat_slice (hx : Normalized x) (hp : p ∈ domain R₀.row V.width h)
    (hm : m ≤ (itinerary V.word i).length) :
    (roll R₀ x p).1 ∈ ⋃ a ∈ Finset.range m, V.floorSet i a ↔ p ∈ sliceAt R₀.row V.width i m := by
  obtain ⟨j,hj,hy⟩ := hp
  have hk := (V.flattened hx hj hy).1
  simp only [mem_iUnion,Finset.mem_range,sliceAt,mem_prod,mem_Ico]
  constructor
  · rintro ⟨a,ha,he⟩
    have heq : (j,⌊p.2⌋₊) = (i,a) := Classical.byContradiction fun h₀ ↦ disjoint_left.mp
      (V.path.level_disjoint R₀.valid V.cut (V.floor_short hy) (ha.trans_le hm) h₀) hk he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact ⟨hj,hy.1,(Nat.floor_lt hy.1).mp ha⟩
  rintro ⟨hi,_,hh⟩
  have hv := R₀.sound
  have he := piece_unique V.positive hj hi (hv.2.2 j).1 (hv.2.2 i).1
  subst j
  exact ⟨_,(Nat.floor_lt hy.1).mpr hh,hk⟩

end Stage
end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage R₀ x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

theorem scan_slice (hx : Normalized x) (H : 0 < total h) (hp : p ∈ squareUnit)
    (hm : m ≤ (itinerary V.word i).length) :
    p.1 ∈ ⋃ a ∈ Finset.range m, V.floorSet i a ↔
    V.scan p ∈ sliceAt R₀.row (total h • V.width) i ((total h)⁻¹*m) := by
  obtain ⟨hu,he⟩ := V.right_flat hx hp
  have hk := V.flat_slice hx hu hm
  rw [he] at hk
  rw [hk]
  change _ ↔ total h * (V.unflat p).1 ∈ piece R₀.row.top (total h • V.width) i ∧
    (total h)⁻¹ * (V.unflat p).2 ∈ Ico 0 ((total h)⁻¹*m)
  simp only [sliceAt,mem_prod,piece_smul H,mem_Ico,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr H),mul_lt_mul_iff_right₀ (inv_pos.mpr H)]

end Stage
end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

def dispute {Y : Type*} (f : Y → Y) (S : Set Y) : Set Y := {a | ¬ (a ∈ S ↔ f a ∈ S)}

theorem dispute_meas {Y : Type*} [MeasurableSpace Y] {f : Y → Y} {S : Set Y}
    (hf : Measurable f) (hs : MeasurableSet S) : MeasurableSet (dispute f S) := by
  have he : dispute f S = (S \ f ⁻¹' S) ∪ (f ⁻¹' S \ S) := by
    ext a
    simp only [dispute,mem_ofPred_eq,mem_union,Set.mem_sdiff,mem_preimage]
    tauto
  rw [he]
  exact (hs.diff (hs.preimage hf)).union ((hs.preimage hf).diff hs)

theorem scan_loss {P : Rows (Fin (n+2))} {Y : Type*} [MeasurableSpace Y] {M : Measure Y} {f : Y → Y}
    {s : Y → Plane} {g : Plane → Plane} (hs : MeasurePreserving s M
      (volume.restrict (domain P w r))) (hg : Measurable g)
    {E : Set Y} {S : Set Plane} (hS : MeasurableSet S)
    (hf : MeasurePreserving f M M) (he : ∀ᵐ a ∂M, a ∈ E ↔ s a ∈ S)
    (hc : ∀ᵐ a ∂M, g (s a) = s (f a)) :
    volume.real (dispute g S ∩ domain P w r) = M.real (dispute f E) := by
  have h := dispute_meas hg hS
  rw [measureReal_def,← Measure.restrict_apply h,← hs.measure_preimage h.nullMeasurableSet,
    measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [he,hc,hf.quasiMeasurePreserving.ae he] with a ha hca hfa
  simp only [mem_preimage,dispute,mem_ofPred_eq,hca,ha,hfa]

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem square_full : ∀ᵐ p ∂μ.prod μ, p ∈ squareUnit := by
  rw [← square_law]
  exact ae_restrict_mem square_meas

theorem toss_dispute (S : Set ℝ) (k : ℕ) :
    (μ.prod μ).real (dispute (toss R₀ x k) (Prod.fst ⁻¹' S)) =
      μ.real (Cuts.failAt (exchange R₀.π (R₀.strip x)) (Motion.flag S) k) := by
  have he : dispute (toss R₀ x k) (Prod.fst ⁻¹' S) =
      Cuts.failAt (exchange R₀.π (R₀.strip x)) (Motion.flag S) k ×ˢ (univ : Set ℝ) := by
    rw [Motion.fail_eq]
    ext p
    change (¬ (p.1 ∈ S ↔ (exchange R₀.π (R₀.strip x))^[k] p.1 ∈ S)) ↔ _
    simp only [mem_prod,mem_univ,and_true,mem_union,Set.mem_sdiff,mem_preimage]
    tauto
  rw [he,measureReal_def,Measure.prod_prod,measure_univ,mul_one]
  rfl

theorem msource (s : ℝ) : Measurable (source R₀ x s) :=
  (mflatten (x := x) (R₀ := R₀)).comp ((measurable_const.mul measurable_fst).prodMk
    (measurable_const.mul measurable_snd))

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem area_limit {Y : Type*} [MeasurableSpace Y] {M : Measure Y}
    {Z S : Set Y} {E : ℕ → Set Y} (hz : MeasurableSet Z) (hf : M Z ≠ ⊤)
    (he : ∀ j, MeasurableSet (E j)) (hs : MeasurableSet S)
    (hb : ∀ j, E j ⊆ Z) (hc : ∀ᵐ a ∂M, ∀ᶠ j in atTop, a ∈ E j ↔ a ∈ S) :
    Tendsto (fun j ↦ M.real (E j)) atTop (𝓝 (M.real S)) := by
  have hi : Integrable (Z.indicator (fun _ ↦ (1 : ℝ))) M :=
    (integrable_indicator_iff hz).mpr (integrableOn_const hf)
  have hm (j : ℕ) : Measurable ((E j).indicator fun _ ↦ (1:ℝ)) := measurable_const.indicator (he j)
  have hl := tendsto_integral_of_dominated_convergence
    (F := fun j ↦ (E j).indicator (fun _ ↦ (1 : ℝ))) (f := S.indicator (fun _ ↦ (1 : ℝ)))
    _ (fun j ↦ (hm j).aestronglyMeasurable) hi
  have hn (j : ℕ) : ∀ᵐ a ∂M, ‖(E j).indicator (fun _ ↦ (1:ℝ)) a‖ ≤
      Z.indicator (fun _ ↦ (1:ℝ)) a := by
    refine .of_forall fun a ↦ ?_
    by_cases ha : a ∈ E j
    · simp [ha,hb j ha]
    by_cases hu : a ∈ Z <;> simp [ha,hu]
  have ht : ∀ᵐ a ∂M, Tendsto (fun j ↦ (E j).indicator (fun _ ↦ (1:ℝ)) a) atTop
      (𝓝 (S.indicator (fun _ ↦ (1:ℝ)) a)) := by
    filter_upwards [hc] with a ha
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha] with j hj
    by_cases hh : a ∈ S
    · rw [indicator_of_mem hh,indicator_of_mem (hj.mpr hh)]
    rw [indicator_of_notMem hh,indicator_of_notMem (mt hj.mp hh)]
  have hv (s : Set Y) (h : MeasurableSet s) :
      (∫ a, s.indicator (fun _ ↦ (1:ℝ)) a ∂M) = M.real s := integral_indicator_one h
  simpa only [hv S hs,fun j ↦ hv _ (he j)] using hl hn ht

end PMix.Lineage
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem generic_line (K : Subfield ℝ) [Countable K] (t : ℝ) :
    ∀ᵐ x : ℝ, x+t ∉ K := by
  rw [ae_iff]
  refine measure_mono_null ?_ ((countable_range (fun a : K ↦ (a : ℝ)-t)).measure_zero volume)
  intro x hx
  have h : x+t ∈ K := not_not.mp hx
  exact ⟨⟨x+t,h⟩,add_sub_cancel_right x t⟩

theorem generic_plane (K : Subfield ℝ) [Countable K] (t : ℝ) :
    ∀ᵐ p : Plane, p.1 ∉ K ∧ p.2+t ∉ K := by
  rw [Measure.volume_eq_prod]
  have h : ∀ᵐ x : ℝ, x ∉ K := by simpa only [add_zero] using generic_line K 0
  exact (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae (generic_line K t))

end PMix.Lineage
end


section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

variable (C : Sheet (n+2))

variable {i : Fin (n+2)} {y : ℝ}

theorem read_domain (a : C.Points) : C.read a ∈ domain C.row C.w C.r :=
  ⟨C.label a,C.in_piece a,C.ht_in a⟩

theorem read_area :
    MeasurePreserving C.read C.area (volume.restrict (domain C.row C.w C.r)) := by
  refine ⟨C.read_meas,?_⟩
  ext S hS
  rw [Measure.map_apply C.read_meas hS,C.area_apply,Measure.restrict_apply hS]
  congr 1
  ext p
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨ha,read_domain C a⟩
  rintro ⟨hp,i,hi,hy⟩
  have he : C.read (C.put p.1 p.2) = p := C.recover hi hy
  exact ⟨_,show C.read (C.put p.1 p.2) ∈ S by rwa [he],he⟩

theorem layer_slice : C.Layer (C.read ⁻¹' sliceAt C.row C.w i y) := by
  have he (p : C.Points) : C.read p ∈ sliceAt C.row C.w i y ↔ C.label p = i ∧ C.ht p ∈ Ico 0 y := by
    have hv := C.valid
    constructor
    · exact fun hp ↦ ⟨piece_unique C.pos (C.in_piece p) hp.1
        (hv.2.2 _).1 (hv.2.2 _).1,hp.2⟩
    rintro ⟨rfl,hp⟩
    exact ⟨C.in_piece p,hp⟩
  intro p q hl ht
  simp only [mem_preimage,he,hl,ht]

end PMix.Lineage
end
