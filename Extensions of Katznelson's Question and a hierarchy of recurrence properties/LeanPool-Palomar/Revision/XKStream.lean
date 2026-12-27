module
public import Revision.XKBasis
public import Revision.XKPoly
public import Revision.XKNhd
public import Mathlib.Combinatorics.Hindman

/-! The complementary sums of a stream supply every lower vertex from the original finite-sums set. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {I : Type} [Fintype I] [DecidableEq I]
def gap (a : I → ℤ) (A : Finset I) : ℤ := ∑ i : I, if i ∈ A then 0 else a i

theorem top_gap (a : I → ℤ) : gap a Finset.univ = 0 := by simp [gap]

theorem gap_mem {m : ℕ} (a : Stream' ℤ) {A : Finset (Fin m)}
    (h : A ≠ Finset.univ) :
    Hindman.FS a (gap (fun i => a.get i.val) A) := by
  let B := Finset.univ \ A
  have hb : B.Nonempty := Finset.sdiff_nonempty.mpr (by
    exact fun ha => h (Finset.Subset.antisymm (Finset.subset_univ _) ha))
  have he : gap (fun i => a.get i.val) A = ∑ i ∈ B, a.get i.val := by
    have hu : B = Finset.univ.filter (fun i => i ∉ A) := by ext; simp [B]
    rw [hu,Finset.sum_filter]
    simp [gap,ite_not]
  rw [he]
  have hv := Hindman.FS.finsetSum a (B.image Fin.val) (hb.image _)
  rwa [Finset.sum_image (Fin.val_injective.injOn)] at hv


end Katznelson.RightGroup
end
