module

public import PCoeff.MosaicStretch
public import PCoeff.MosaicUnitGap

/-! # A single return gap of any specified tour count -/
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


include C

theorem excursion (hc : Clean (A++J)) (h : Axis p o w U V)
    (hl : Buffer p w (o::U) l) (n : ℕ) :
    ∃ H : Block p A J 1, ∃ q,
      growsAt p w (V++[o]) n q ∧ spell H = (J++l)++(q++A) := by
  obtain ⟨q,hq⟩ := h.top_power n
  have hw : product ℝ q *ᵥ atom w = atom w := by
    rw [stretch_eq h hq,stretch,long_atom (rail_of h),mul_zero,zero_smul,add_zero]
  have hg : FirstGap p A J (l++q) := unit_gap C hc (hl.walk.append hq.1)
    (w := w) (o := o) (by rw [product_append,← mulVec_mulVec,hw,hl.unit_entry h])
  let H : Block p A J 1 := fun _ ↦ ⟨l++q,hg⟩
  exact ⟨H,q,hq,by rw [spell_one]; simp only [H,Rauzy.segment,List.append_assoc]⟩

theorem left_pad (h : Axis p o w U V) (hl : Buffer p w (o::U) l) :
    Pad p w (J++l) ∧ ∀ i j, 0 < product ℝ (J++l) i j :=
  ⟨⟨_,_,_,C.right,h.2.2.1,hl,rfl⟩,fun i j ↦ (C.rp i j).trans_le (entry_left _ _ _ _)⟩

end Mosaic

end PMix.Fixed
