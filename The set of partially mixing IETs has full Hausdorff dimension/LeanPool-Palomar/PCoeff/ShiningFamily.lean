module

public import PCoeff.AbsoluteChannel
public import PCoeff.LineagePressure

/-! # Selecting a finite family of sections lit in absolute homology -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Radial
open scoped Classical
variable {π : Equiv.Perm (Fin (n+2))} (S : Shining π) {u p : ℝ}


def sectionLit := sectionOf S.cut S.margin _ S.bd

def bright (hk : 4 ≤ n+2) (i : Index (n+2)) := Classical.choice (shining_exists hk i.property)

def lighted (hk : 4 ≤ n+2) (i : Index (n+2)) := sectionLit (bright hk i)

def clans (hk : 4 ≤ n+2) (i : Index (n+2)) := (bright hk i).toMark.orders

theorem in_clans (hk : 4 ≤ n+2) (i : Index (n+2)) : i.val ∈ clans hk i := (bright hk i).earlier

theorem light_covers (hk : 4 ≤ n+2) (i : Index (n+2)) :
    (lighted hk i).Cover (clans hk i) := (bright hk i).upper

end PMix.Lineage
