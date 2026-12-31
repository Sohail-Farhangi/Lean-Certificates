module

public import PCoeff.LineageClear
public import PCoeff.TapeClearLimits

/-! # A criterion on a specified expansion rather than a canonical one -/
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


theorem tape_eq {ξ} (h : Writes (U.symbols ω) ξ) : U.tape ω = ξ := by
  funext j
  have e := ((writes (U.symbols ω) (j+1)).symm.trans (h (j+1)))
  rw [flat_word,flat_word] at e
  exact congrFun (List.ofFn_injective e)
    ⟨j,lt_of_lt_of_le (Nat.lt_succ_self j) (concat_long _ _)⟩

theorem pm_words (nonflat : ¬Fixed.Order.Flat U.ch.row) (reg : Fit D δ U.initialHeight ω)
    {a : ℝ} (ha : 0 < a) (hs : a < Defect.Room.fine (n+2) U.ch.eps)
    {W ξ} (hW : U.symbols ω = W) (he : Writes W ξ)
    (hf : ∀ v Y, LimitAt W v Y → (U.ch.spot (unroll Y) 0).free)
    (hh : ∀ v Y, LimitAt W v Y →
      Clear U.ch.cut U.ch.standard (test U.ch.row U.ch.L U.ch.R) a Y) :
    PM (U.init.old (U.ch.cut.br.code ξ)) a := by
  subst W
  rw [← U.tape_eq he]
  exact U.pm_test nonflat reg ha hs hf hh

end Atlas

end PMix.Lineage
