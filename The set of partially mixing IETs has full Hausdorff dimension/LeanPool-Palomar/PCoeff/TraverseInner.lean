module

public import PCoeff.TraverseStarts

/-! # Charging failures at either end of a strip -/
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


theorem inner (hp : p.Valid) (hx : ∀ i, 0 < x i) (i : Fin k) (f : Fin k → ℝ) (s : ℝ) :
    share (good p x f s)ᶜ (inset p.top x i s) =
      share (good p x f s)ᶜ (inset p.bottom x i s) := by
  have he : (good p x f s)ᶜ ∩ inset p.top x i s =
      (fun t ↦ t + p.jump x i) ⁻¹' ((good p x f s)ᶜ ∩ inset p.bottom x i s) := by
    ext t
    rw [Set.mem_inter_iff,Set.mem_preimage,Set.mem_inter_iff,← inset_translate]
    exact and_congr_left fun ht ↦ not_congr
      (good_top hp hx (in_inset.mp ht).1 (in_inset.mp ht).2 rfl)
  rw [share,he,measureReal_def,measure_preimage_add_right]
  rfl

theorem exits (hp : p.Valid) (hx : ∀ i, 0 < x i) (i : Fin k) (f : Fin k → ℝ) (s : ℝ) :
    share (good p x f s)ᶜ (piece p.top x i) ≤
      share (good p x f s)ᶜ (piece p.bottom x i) + |s| := by
  refine (inset_bound ..).2.trans (add_le_add ?_ le_rfl)
  rw [inner hp hx]
  exact (inset_bound ..).1

theorem split_share (hp : p.Valid) (hx : ∀ i, 0 < x i) (hg : MeasurableSet G) :
    share G (base x) = ∑ i, share G (piece p.top x i) := by
  have he : G ∩ base x = ⋃ i, G ∩ piece p.top x i := by
    ext t
    constructor
    · rintro ⟨ht,hb⟩
      obtain ⟨i,hi⟩ := hp.top_cover hb
      exact mem_iUnion.mpr ⟨i,ht,hi⟩
    intro ht
    obtain ⟨i,hi,hb⟩ := mem_iUnion.mp ht
    exact ⟨hi,piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i hb⟩
  have hd : Pairwise (fun i j ↦ Disjoint (G ∩ piece p.top x i) (G ∩ piece p.top x j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ ha hb ↦
      hij (piece_unique hx ha.2 hb.2 (hp.2.2 i).1 (hp.2.2 j).1)
  simp only [share,measureReal_def]
  rw [he,measure_iUnion hd (fun _ ↦ hg.inter measurableSet_Ico),tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ piece_finite G i p.top x)]

end Traverse
end PMix.Fixed
