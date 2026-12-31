module

public import PCoeff.BankCarry
public import PCoeff.MosaicEnds

/-! # Success on the interior of a tower with the target period -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Twins
open PMix.Fixed.Order PMix.Fixed.Mosaic


theorem inside (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (hs : s = r.jump x ⬝ᵥ f)
    (hf : height r (atom i - f) = 0)
    (ha : a ∈ piece r.top x i) (hb : position r.top x i + |s| ≤ a)
    (hn : n < (itinerary l i).length) :
    (p.iet y)^[n] a ∈ good p y (product ℝ l *ᵥ f) s := by
  have hr := h.valid hp
  have hx := (h.width_iff.mp hw).1
  have hu : first s a ∈ piece r.top x i :=
    ⟨le_sub_iff_add_le.mpr ((add_le_add le_rfl
      (max_le (le_abs_self s) (abs_nonneg s))).trans hb),(first_le ..).trans_lt ha.2⟩
  have hv : last s a ∈ piece r.top x i :=
    ⟨le_sub_iff_add_le.mpr ((add_le_add le_rfl
      (max_le (neg_le_abs s) (abs_nonneg s))).trans hb),(last_le ..).trans_lt ha.2⟩
  have he : r.jump x i = s := by rw [hs,← jump_eq hr hf,dot_atom]
  have hz := piece_subset_base hr.1 (fun j ↦ (hr.2.2 j).1) hx i
  apply (Bank.carry hp hy.1 (read_letter h hp hw hu) (read_letter h hp hw hv)
    (read_letter h hp hw ha) hn.le).mp
  apply (common h hp hw (hz ha)).mpr
  refine ⟨hz hu,hz hv,[i],by simp,?_,by rwa [atom_vec]⟩
  rw [follows,follows,hr.iet_apply hx hu,Edge.diff]
  exact ⟨hu,congrArg (first s a + ·) he⟩

end Twins

end Traverse
end PMix.Fixed
