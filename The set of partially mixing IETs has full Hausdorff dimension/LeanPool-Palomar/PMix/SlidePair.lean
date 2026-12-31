module

public import PMix.SlideRight
public import PMix.SlideMapLimit
public import PMix.ObservationRational

/-! # Countably many vertical tests suffice for any finite pair law -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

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

end PMix.Sectors.Board.Rows
