module

public import PCoeff.MosaicRestrictClose

/-! # Scoring a single lap before a positive suffix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)


include C hs

theorem lap_short (hl : Walk p l p) (hq : Walk p q p) (hf : spell H = l++q)
    (hQ : ∀ i j, 0 < product ℝ q i j) (ho : o ≠ w) :
    Short H (product ℝ l *ᵥ atom w) := by
  intro y hy i
  have hy' := (source_base C hs hy).1
  have h₁ := undo_cone hl hs.1 hy'
  rw [hf,undo_append hl hq,dotProduct_mulVec,← undo_height hl hs.1,dot_atom]
  refine lt_of_lt_of_le ?_ (taller hq hs.1 hQ (height_nn h₁) i)
  rw [total_eq,← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
  refine lt_add_of_pos_right _ (Finset.sum_pos' (fun j _ ↦ height_nn h₁ j) ?_)
  exact ⟨o,by simp [ho],(fee_pos C).trans_le
    ((source_floor C hs hy o).trans (height_mono hl hs.1 hy' o))⟩

theorem score (hx : x ∈ slice J) (hf : Short H f)
    (ha : ∀ i, |p.jump (scene H x) ⬝ᵥ f| ≤ scene H x i)
    (he : loss p f (scene H x) y = u * (height p y ⬝ᵥ scene H x)) :
    Wins H u x y f := by
  have hd : 0 < den H x := mass_pos (C.loop H).positiveColumns.col hx.2
  refine ⟨hf,(fun i ↦ ?_),?_⟩
  · have hi := ha i
    rw [scene_jump C H hx,scene,width_map C H hx.2,Pi.smul_apply,smul_eq_mul] at hi
    exact (mul_le_mul_iff_right₀ hd).mp hi
  have ht := level_eq C hs hx hf u y
  have hz : level H u x y f = 0 := sub_eq_zero.mpr he
  rw [hz,eq_comm,mul_eq_zero,or_iff_right hd.ne',Pencil.residual,loss] at ht
  linarith only [ht]

end Mosaic

end PMix.Fixed
