module

public import PCoeff.ClockOrigin
public import PMix.StageTiles
public import PMix.Subfloor

/-! # Towers based at any absolutely clocked initial order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree Matrix
open scoped Matrix
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}


open PMix.Rauzy
structure Docket (n : ℕ) where
  row : Rows (Fin (n+2))
  standard : Fixed.Suspend.Standard row
  origin : Fixed.Clock.Origin row

namespace Docket
variable {n : ℕ} (R₀ : Docket n)

abbrev base := R₀.origin.base
abbrev π := R₀.origin.π
abbrev strip (x : Row (n+2)) := x ∘ R₀.origin.σ
theorem valid : R₀.base.Valid := R₀.origin.valid
theorem sound : R₀.row.Valid := R₀.standard.1
theorem label (x : Row (n+2)) :
    R₀.base.iet x = exchange R₀.π (R₀.strip x) := R₀.origin.label x

theorem norm {x : Row (n+2)} (hx : Normalized x) : Normalized (R₀.strip x) :=
  Fixed.Order.label_norm hx _

end Docket

end PMix.Lineage
