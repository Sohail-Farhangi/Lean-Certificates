module

public import PMix.FigureField

/-! # The Board instance at independent roof heights -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set
open Filter
open scoped Matrix Topology

variable {n : ℕ} {w r : Fin (n+1) → ℝ}

namespace Layout
variable [NeZero n] (L : Layout w r)

def board : Board L.radius n where
  many := L.many
  odd := L.odd
  epos := L.good_ε.1
  w := w
  r := r
  a := L.a
  W := total w
  D := L.D
  L := left w
  R := right w
  vert := L.vert
  band := L.band
  small := L.good_ε.2.1
  wide := L.good_ε.2.2.1
  narrower := L.good_ε.2.2.2
  baseL i := (bounds w L.pos i).1
  baseR i := (bounds w L.pos i).2
  start := begin_left w
  step := advance w
  finish := finish_right w
  kL := L.kl
  kR := L.kb
  kw := L.kw
  kr := L.kr
  ka i _ := L.ka i
  indep := inj L.indep

end Layout
end PMix.Reversal.Figure
