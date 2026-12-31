module

public import PCoeff.LineageChart

/-! # The two projections of the actual grouped names -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)

open PMix.Fixed PMix.Fixed.Tape PMix.Fixed.Beds
variable {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}


variable (ω : ℕ → Fin U.m) (b : ℕ)

theorem real_patch (i : ℤ) (hi : 0 ≤ (b:ℤ)+i) (q : ℕ) :
    patch (U.bundles (U.cell ω b)) i q =
      concat (fun j ↦ U.symbols ω (((b:ℤ)+i).toNat+j)) q := by
  unfold patch
  congr 1
  funext j
  change U.label (ω ((b:ℤ)+(i+j)).toNat) = U.label (ω (((b:ℤ)+i).toNat+j))
  congr 2
  omega

theorem letters_front (j : ℕ) :
    U.history (U.cell ω b) (0+j) = U.tape ω (U.index ω b + j) := by
  have ht := unroll_patch (U.bundles (U.cell ω b)) 0 (j+1)
  rw [seam_zero,U.real_patch ω b 0 (by omega),add_zero,Int.toNat_natCast] at ht
  have hw := (writes (U.symbols ω)).segment b (j+1)
  have he := ht.trans hw
  rw [Window.segment,flat_word] at he
  exact congrFun (List.ofFn_injective he)
    ⟨j,lt_of_lt_of_le (Nat.lt_succ_self j) (concat_long _ _)⟩

theorem chart_width : (U.chart (U.cell ω b)).w = U.atWidth ω b := by
  exact congrArg U.ch.cut.br.code (funext (U.letters_front ω b))

end Atlas

end PMix.Lineage
