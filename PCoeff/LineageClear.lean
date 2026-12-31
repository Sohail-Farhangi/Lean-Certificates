module

public import PCoeff.LineageMark
public import PCoeff.TapeClear
public import PCoeff.PlantSupply

/-! # Mixing from the tests on two-sided accumulation histories -/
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


theorem symbol_limit (u : U.states ω) :
    ∃ v, LimitAt (U.symbols ω) v (U.bundles u.val) := by
  obtain ⟨b,hb,hs⟩ := (show MapClusterPt u.val atTop (U.cell ω) from u.property).tendsto_subseq
  exact ⟨b,hb.tendsto_atTop,U.bundles_limit hs⟩

open Radial

theorem pm_test (nonflat : ¬Fixed.Order.Flat U.ch.row) (reg : Fit D δ U.initialHeight ω)
    {a : ℝ} (ha : 0 < a) (hs : a < Defect.Room.fine (n+2) U.ch.eps)
    (hf : ∀ v Y, LimitAt (U.symbols ω) v Y → (U.ch.spot (unroll Y) 0).free)
    (hh : ∀ v Y, LimitAt (U.symbols ω) v Y →
      Clear U.ch.cut U.ch.standard (test U.ch.row U.ch.L U.ch.R) a Y) :
    PM (U.init.old (U.ch.cut.br.code (U.tape ω))) a := by
  have hz (u : U.states ω) : (U.chart u.val).free := by
    obtain ⟨v,hv⟩ := U.symbol_limit u
    exact hf v _ hv
  rw [U.init.old_eq]
  apply (U.mark nonflat reg hz).partial_mixing ha hs
  intro u
  obtain ⟨v,hv⟩ := U.symbol_limit u
  exact ⟨U.history u.val,rfl,hh v _ hv⟩

end Atlas

end PMix.Lineage
