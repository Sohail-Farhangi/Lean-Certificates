module

public import PCoeff.FabricBands
public import PMix.SlideWeights
public import PMix.SlideArea
public import PMix.SlideRight
public import PMix.SlidePair
public import PMix.BundlePair

/-! # Right continuity, areas and planar snapshots -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}

open Finset

def weights (ν : Measure C.Points) (i : Fin k) := ν.real (C.tile i)

theorem tile_apart {i j : Fin k} (h : i ≠ j) : Disjoint (C.tile i) (C.tile j) := by
  exact Set.disjoint_left.mpr fun p hp hq ↦
    h ((show C.label p = i from hp).symm.trans hq)

theorem weight_sum [IsFiniteMeasure ν] (S : Finset (Fin k)) :
    ∑ i ∈ S, C.weights ν i = ν.real (C.label ⁻¹' (S : Set (Fin k))) := by
  have he : C.label ⁻¹' (S : Set (Fin k)) = ⋃ i ∈ S, C.tile i := by
    ext p
    simp [tile]
  rw [he,measureReal_biUnion_finset (fun _ _ _ _ h ↦ C.tile_apart h) (fun i _ ↦ C.mtile i)]
  rfl

theorem total_weight [IsProbabilityMeasure ν] : ∑ i, C.weights ν i = 1 := by
  rw [C.weight_sum]
  simp

theorem split_real [IsFiniteMeasure ν] {E : Set C.Points} (he : MeasurableSet E) :
    ν.real E = ∑ i, ν.real (C.tile i ∩ E) := by
  have hh : E = ⋃ i ∈ Finset.univ, C.tile i ∩ E := by
    ext p
    simp [tile]
  conv_lhs => rw [hh]
  rw [measureReal_biUnion_finset (fun _ _ _ _ h ↦
    (C.tile_apart h).mono inter_subset_left inter_subset_left)
    (fun i _ ↦ (C.mtile i).inter he)]


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}

theorem image_tile (i : Fin k) :
    C.read '' C.tile i = Ico (C.L i) (C.L i+C.w i) ×ˢ Ico 0 (C.r i) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨p,hp,he⟩
    rw [← he]
    rw [← show C.label p = i from hp]
    refine ⟨?_,C.ht_in p⟩
    change C.L (C.label p)+p.val.1.val.2 ∈ Ico _ _
    exact ⟨le_add_of_nonneg_right p.val.1.property.1,add_lt_add_right p.val.1.property.2 _⟩
  · rintro ⟨⟨hl,hu⟩,hy⟩
    change C.L i ≤ x at hl
    change x < C.L i+C.w i at hu
    have hx : x-C.L i ∈ Ico 0 (C.w i) := ⟨sub_nonneg.mpr hl, by linarith⟩
    refine ⟨C.put (C.L i+(x-C.L i)) y,?_,?_⟩
    · rw [C.coords hx hy]
      rfl
    · rw [C.on_tile hx hy,add_sub_cancel]

theorem tile_area (i : Fin k) :
    C.area (C.tile i) = ENNReal.ofReal (C.r i * C.w i) := by
  rw [C.area_apply,C.image_tile,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Ico,Real.volume_Ico,add_sub_cancel_left,sub_zero,mul_comm (C.r i),
    ENNReal.ofReal_mul (C.pos i).le]

open scoped Matrix

theorem prob (h : C.r ⬝ᵥ C.w = 1) : IsProbabilityMeasure C.area := by
  constructor
  have he : (univ : Set C.Points) = ⋃ i ∈ Finset.univ, C.tile i := by
    ext p
    simp [tile]
  rw [he,measure_biUnion_finset (fun _ _ _ _ h ↦ C.tile_apart h) (fun i _ ↦ C.mtile i)]
  simp only [C.tile_area]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg
    (C.room.pos.trans_le (C.large i)).le (C.pos i).le)]
  exact (congrArg ENNReal.ofReal h).trans ENNReal.ofReal_one


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Points}

theorem read_right (p : C.Points) {t : ℝ} {q : ℕ → ℝ} (hq : ∀ j, t < q j)
    (ht : Tendsto q atTop (𝓝 t)) :
    Tendsto (fun j ↦ C.read (C.V.move (q j) p)) atTop (𝓝 (C.read (C.V.move t p))) := by
  let r := C.V.move t p
  have h₀ : Tendsto (fun j ↦ C.ht r + (q j-t)) atTop (𝓝 (C.ht r)) := by
    simpa using tendsto_const_nhds (x := C.ht r) |>.add (ht.sub_const t)
  refine (tendsto_const_nhds (x := (C.read r).1) |>.prodMk_nhds h₀).congr' ?_
  filter_upwards [h₀.eventually (gt_mem_nhds (C.ht_in r).2)] with j hj
  have hy : C.ht r + (q j-t) ∈ Ico 0 (C.r (C.label r)) :=
    ⟨add_nonneg (C.ht_in r).1 (sub_nonneg.mpr (hq j).le),hj⟩
  have he : C.V.move (q j) p = (⟨(r.val.1,C.ht r+(q j-t)),hy⟩ : C.Points) := by
    conv_lhs => rw [← add_sub_cancel t (q j),C.V.add]
    change C.V.move (q j-t) r = _
    rw [V,RoofMap.realize_time]
    exact C.upMap.project_val (⟨(r.val.1,C.ht r+(q j-t)),hy⟩ : C.Points)
  rw [he]
  rfl

theorem rats_above (t : ℝ) : ∃ q : ℕ → ℚ, (∀ j, t < (q j:ℝ)) ∧
    Tendsto (fun j ↦ (q j:ℝ)) atTop (𝓝 t) := by
  choose q hl hu using fun j : ℕ ↦ exists_rat_btwn
    (show t < t + 1 / ((j:ℝ)+1) from lt_add_of_pos_right t (by positivity))
  refine ⟨q,hl,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ?_ (fun j ↦ (hl j).le) (fun j ↦ (hu j).le)⟩
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_add t


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}

def snapshot : C.Pair → (ℝ × ℝ) × (ℝ × ℝ) := Prod.map C.read C.read

theorem snapshot_emb : MeasurableEmbedding C.snapshot := by
  have := C.std
  apply (show Measurable C.snapshot from C.read_meas.prodMap C.read_meas).measurableEmbedding
  intro p q h
  exact Prod.ext (C.read_inj (congrArg Prod.fst h)) (C.read_inj (congrArg Prod.snd h))

theorem both_meas (t : ℝ) : Measurable (C.V.together.move t) :=
  (C.vertical_meas t).prodMap (C.vertical_meas t)

theorem pair_of_rat [IsFiniteMeasure ν]
    (hv : ∀ q : ℚ, MeasurePreserving (C.V.together.move q) ν ν) (t : ℝ) :
    MeasurePreserving (C.V.together.move t) ν ν := by
  obtain ⟨q,hq,ht⟩ := rats_above t
  let W (j : ℕ) := C.snapshot ∘ C.V.together.move (q j)
  let g := C.snapshot ∘ C.V.together.move t
  have he := C.snapshot_emb
  have hm j : Measurable (W j) := he.measurable.comp (C.both_meas _)
  have hh : Measurable g := he.measurable.comp (C.both_meas _)
  have hw (p : C.Pair) : Tendsto (fun j ↦ W j p) atTop (𝓝 (g p)) :=
    (C.read_right p.1 hq ht).prodMk_nhds (C.read_right p.2 hq ht)
  have ht' (i : ℕ) : ν.map (W i) = ν.map C.snapshot := by
    rw [show W i = C.snapshot ∘ C.V.together.move (q i) from rfl,
      ← Measure.map_map he.measurable (hv _).measurable,(hv _).map_eq]
  have heq : (ν.map (C.V.together.move t)).map C.snapshot = ν.map C.snapshot := by
    rw [Measure.map_map he.measurable (C.both_meas _)]
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hf := Slicing.read_limit (ν := ν) hm hh hw f
    simp only [ht'] at hf
    exact tendsto_nhds_unique hf tendsto_const_nhds
  refine ⟨C.both_meas _,?_⟩
  ext s hs
  have hi := he.measurableSet_image.mpr hs
  have he' := congrArg (fun ρ ↦ ρ (C.snapshot '' s)) heq
  simpa only [Measure.map_apply he.measurable hi,preimage_image_eq _ he.injective] using he'


end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {k : ℕ} (C : Sheet k) {ν : Measure C.Pair}

open PMix.Variation

def snapBack : Graph → C.Pair :=
  Prod.map (fun z : Plane ↦ C.put z.1 z.2) (fun z : Plane ↦ C.put z.1 z.2)

theorem mdecode : Measurable C.snapBack :=
  C.mput.prodMap C.mput

theorem decode_snap (p : C.Pair) : C.snapBack (C.snapshot p) = p :=
  Prod.ext (C.put_inside _) (C.put_inside _)


end PMix.Fixed.Fabric.Sheet
end
