module

public import PMix.PeriodVertical
public import PMix.PeriodPotential

/-! # An invariant of simultaneous vertical motion -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]

namespace Board
namespace Rows
variable {B : Board e n} (C : B.Rows)


abbrev Pair := C.Points × C.Points

def dx (p : C.Pair) := (C.read p.2).1 - (C.read p.1).1
def dy (p : C.Pair) := (C.read p.2).2 - (C.read p.1).2

def correction (p : C.Pair) := C.dx p - Period.potential B.r B.v (C.dy p)

theorem correct (p : C.Pair) (s : ℝ) :
    C.correction (Prod.map (C.V.move s) (C.V.move s) p) = C.correction p := by
  obtain ⟨c,hc,hc'⟩ := C.period p.1 s
  obtain ⟨d,hd,hd'⟩ := C.period p.2 s
  let q := Prod.map (C.V.move s) (C.V.move s) p
  have h : C.dy q - C.dy p = Period.coord B.r (d-c) := by
    simp only [q,dy,Prod.map_fst,Prod.map_snd,map_sub,← hd,← hc]
    ring
  have hu := Period.potential_sub B.r B.v B.indep h
  rw [map_sub,← hd',← hc'] at hu
  change C.dx q - _ = C.dx p - _
  have hq : C.dx q = (C.read (C.V.move s p.2)).1 - (C.read (C.V.move s p.1)).1 := rfl
  rw [hq,dx]
  linarith

end Rows
end Board
end PMix.Sectors
