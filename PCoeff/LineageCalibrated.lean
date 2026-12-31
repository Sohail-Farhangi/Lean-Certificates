module

public import PCoeff.LineageTapeTest

/-! # A criterion independent of the chosen finite names -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Beds PMix.Fixed.Radial
variable {π : Equiv.Perm (Fin (n+2))} (C : Channeled π) (O : Origin C.row)
  {a p u : ℝ} {ι : Type} [Fintype ι]


abbrev Parcel := Bundle (Gaps C.row C.L C.R)

def Calibrated (W : ℕ → Parcel C) : Prop :=
  ∃ m : ℕ, ∃ L : Fin m → Parcel C, ∃ ω : ℕ → Fin m, ∃ δ : ℝ,
    let U : Atlas n := ⟨π,C,O,m,L⟩
    ∃ D : Settings U.mat, U.symbols ω = W ∧ Fit D δ U.initialHeight ω

def Unrelated (W : ℕ → Parcel C) : Prop :=
  ∀ v Y, LimitAt W v Y → (C.spot (unroll Y) 0).free

theorem pm_words (nonflat : ¬Fixed.Order.Flat C.row)
    (ha : 0 < u) (hs : u < Defect.Room.fine (n+2) C.eps)
    {W : ℕ → Parcel C} {ξ} (he : Writes W ξ) (hc : Calibrated C O W)
    (hf : Unrelated C W) (hh : ∀ v Y, LimitAt W v Y →
      Clear C.cut C.standard (test C.row C.L C.R) u Y) :
    PM (O.old (C.cut.br.code ξ)) u := by
  obtain ⟨m,L,ω,δ,D,hW,reg⟩ := hc
  let U : Atlas n := ⟨π,C,O,m,L⟩
  exact U.pm_words nonflat reg ha hs hW he hf hh

end PMix.Lineage
