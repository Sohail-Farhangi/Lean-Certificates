module

public import Sharp.ReturnBlocks
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Encodable

/-! # Disjoint Hamming blocks and cofinite recurrence in the Boolean group -/

@[expose] public section

noncomputable section
open Finset Filter MeasureTheory

namespace Sharp

/-- The countably infinite direct sum, *not* the compact product. -/
abbrev BoolGroup := ℕ →₀ Bit

def insertBlock (i : ℕ) (x : Cube (blockAt i).n) : BoolGroup :=
  ∑ j : Fin (blockAt i).n, Finsupp.single (Nat.pair i j) (x j)

theorem insertBlock_apply (i : ℕ) (x : Cube (blockAt i).n) (j : Fin (blockAt i).n) :
    insertBlock i x (Nat.pair i j) = x j := by
  simp [insertBlock, Finsupp.finsetSum_apply, Finsupp.single_apply, Nat.pair_eq_pair, Fin.val_inj]

theorem insertBlock_add (i : ℕ) (x y : Cube (blockAt i).n) :
    insertBlock i (x+y) = insertBlock i x + insertBlock i y := by
  simp [insertBlock, Finsupp.single_add, sum_add_distrib]

def boolFamily (s : ℝ) : Set BoolGroup :=
  {g | ∃ i, s ≤ tag i ∧ ∃ x, wt x = (blockAt i).d ∧ g = insertBlock i x}

theorem block_nonzero {i : ℕ} {x : Cube (blockAt i).n} (hx : wt x = (blockAt i).d) :
    x ≠ 0 := fun e => (blockAt i).dp.ne' (hx.symm.trans (wt_eq_zero.mpr e))

theorem bool_zero (s : ℝ) : 0 ∉ boolFamily s := by
  rintro ⟨i, -, x, hx, e⟩
  exact block_nonzero hx (funext fun j => by rw [← insertBlock_apply i x j, ← e]; rfl)

theorem boolean_escape (F : Set BoolGroup) (hf : F.Finite) :
    ∀ᶠ i in atTop, ∀ x : Cube (blockAt i).n, wt x = (blockAt i).d → insertBlock i x ∉ F := by
  obtain ⟨N,hN⟩ := (hf.image (fun g => g.support.sup id)).bddAbove
  filter_upwards [eventually_gt_atTop N] with i hi
  intro x hx hg
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (block_nonzero hx)
  have hm : Nat.pair i j ∈ (insertBlock i x).support :=
    Finsupp.mem_support_iff.mpr (by rw [insertBlock_apply]; exact hj)
  exact hi.not_ge ((Nat.left_le_pair i j).trans
    ((Finset.le_sup (f := id) hm).trans (hN ⟨_, hg, rfl⟩)))

theorem boolean_nice {s : ℝ} (hs : 2 < s) : GroupNice (boolFamily s) s := by
  intro X m st μ pm S A hA hpos
  let U := fun i x => S.T (insertBlock i x) ⁻¹' A
  refine returns_blocks (μ := μ) hs hpos U
    (fun _ _ => (S.mp _).measurable hA)
    (fun _ _ => (S.mp _).measureReal_preimage hA.nullMeasurableSet) ?_
  intro F hf
  filter_upwards [boolean_escape F hf] with i hi
  intro htag x y hxy
  let g := insertBlock i (x+y)
  refine ⟨g, ⟨i, htag.le, x+y, hxy, rfl⟩, hi _ hxy, ?_⟩
  have eq : S.T g ∘ S.T (insertBlock i x) = S.T (insertBlock i y) := by
    ext z
    rw [Function.comp_apply, ← S.add, show g + insertBlock i x = insertBlock i y by
      unfold g
      rw [← insertBlock_add, add_right_comm, cube_double, zero_add]]
  change corr μ A (S.T g) = _
  rw [corr, ← (S.mp (insertBlock i x)).measureReal_preimage
    (hA.inter ((S.mp g).measurable hA)).nullMeasurableSet,
    Set.preimage_inter, ← Set.preimage_comp, eq]

end Sharp
