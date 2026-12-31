module

public import PMix.ZipBorel
public import PMix.ZipStretch
public import PMix.ZipBijection

/-! # The recoding is an area-preserving isomorphism -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory
namespace Return
variable (C : B.Rows) (D : T.Rows)


variable (F : Return B T c)
include F

include C D in
theorem enters {x : ℝ} (hx : x ∈ Ico 0 T.W) : c*x ∈ Ico 0 B.W := by
  obtain ⟨l,hl,he,_⟩ := F.path
  have hw : Widths l B.w (c • T.w) :=
    hl.width_iff.mpr ⟨fun i ↦ mul_pos F.pos (T.pos i),he⟩
  rw [← row_width C]
  rw [← row_width D] at hx
  have hp := reversal_valid n
  obtain ⟨i,hi⟩ := hp.top_cover hx
  exact hl.base_subset hp hw
    (piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) (hl.width_iff.mp hw).1 i
      ((piece_smul F.pos).mpr hi))

theorem embedding : MeasurableEmbedding (unwrap C D c) := by
  have := C.std
  have := D.std
  exact (borel C D c).measurableEmbedding (F.inj C D)

theorem displacement (p : D.Points) :
    C.read (unwrap C D c p) - planeStretch c (D.read p) ∈
      range (fun d : K × K ↦ (d.1.val,d.2.val)) := by
  have hp := F.enters C D (x := (D.read p).1) (D.top p.val.1).property
  rw [← row_width C] at hp
  obtain ⟨i,hi⟩ := (reversal_valid n).top_cover hp
  have h0 : (0:ℝ) ∈ Ico 0 (B.r i) := ⟨le_rfl,B.band.pos.trans_le (B.large i)⟩
  have h := C.v_jump (c⁻¹*(D.read p).2) (C.put (c*(D.read p).1) 0)
  rw [C.up,zero_add,read_piece C hi h0] at h
  simp only [sub_zero] at h
  exact ⟨(⟨_,h.1⟩,⟨_,h.2⟩),rfl⟩

theorem preserve [Countable K] : MeasurePreserving (unwrap C D c) D.area C.area := by
  have hm := F.embedding C D
  refine ⟨hm.measurable,?_⟩
  ext s hs
  have hu := planeStretch_embed F.pos.ne'
  have h := volume_translate (hs.preimage hm.measurable) (hu.comp D.embed)
    C.embed hm (countable_range (fun d : K × K ↦ (d.1.val,d.2.val))) (fun p _ ↦ F.displacement C D p)
  rw [image_preimage_eq _ (F.onto C D),image_comp] at h
  rw [Measure.map_apply hm.measurable hs,D.area_apply,C.area_apply,h]
  have hr := D.embed.measurableSet_image.mpr (hs.preimage hm.measurable)
  have hh := congrArg (fun μ : Measure (ℝ × ℝ) ↦
    μ (planeStretch c '' (D.read '' (unwrap C D c ⁻¹' s)))) (planeStretch_area F.pos.ne').map_eq
  rw [Measure.map_apply hu.measurable (hu.measurableSet_image.mpr hr),
    preimage_image_eq _ hu.injective] at hh
  exact hh

end Return
end PMix.Zip
