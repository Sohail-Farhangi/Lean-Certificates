module

public import PCoeff.FabricBijection
public import PCoeff.FabricJac

/-! # The unnormalized area change is a single factor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}

open scoped Matrix
variable {B T U : Sheet k}

namespace Route
variable (F : Route B T c h)


include F

theorem embedding : MeasurableEmbedding (back B T c h) := by
  have := T.std
  exact measurable.measurableEmbedding F.inj

theorem displacement (q : T.Points) :
    B.read (back B T c h q) - stretch2 c h (T.read q) ∈
      Set.range (fun d : B.field × B.field ↦ (d.1.val,d.2.val)) := by
  obtain ⟨l,hl,hw,_⟩ := F.height_path
  have hp := piece_subset_base T.valid.1 (fun a ↦ (T.valid.2.2 a).1)
    (hl.width_iff.mp hw).1 _ ((piece_smul F.pos).mpr (T.in_piece q))
  obtain ⟨i,hi⟩ := B.valid.top_cover (hl.base_subset B.valid hw hp)
  have he := B.v_jump (h*(T.read q).2) (B.put (c*(T.read q).1) 0)
  rw [B.up,zero_add,B.recover hi ⟨le_rfl,B.live _⟩] at he
  simp only [sub_zero] at he
  exact ⟨(⟨_,he.1⟩,⟨_,he.2⟩),rfl⟩

theorem area (E : Set B.Points) (he : MeasurableSet E) :
    T.area (back B T c h ⁻¹' E) = jac c h * B.area E := by
  have := B.countable
  have hm := F.embedding
  have hu := project_embed F.pos F.high
  have he' := he.preimage hm.measurable
  have h₀ := volume_translate he' (hu.comp T.embed) B.embed hm
    (countable_range (fun d : B.field × B.field ↦ (d.1.val,d.2.val)))
    (fun p _ ↦ F.displacement p)
  rw [image_preimage_eq _ F.onto,image_comp] at h₀
  rw [T.area_apply,B.area_apply,h₀]
  have hv := T.embed.measurableSet_image.mpr he'
  have h₁ := congrArg (fun μ : Measure (ℝ × ℝ) ↦
      μ (stretch2 c h '' (T.read '' (back B T c h ⁻¹' E)))) (project_area F.pos F.high)
  rw [Measure.map_apply hu.measurable (hu.measurableSet_image.mpr hv),
    preimage_image_eq _ hu.injective,Measure.smul_apply,smul_eq_mul] at h₁
  exact h₁

end Route

end Fabric

end PMix.Fixed
