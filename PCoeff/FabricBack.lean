module

public import PCoeff.FabricRoute
public import PCoeff.FabricHorizontal
public import PMix.ZipSlice

/-! # Intertwining the two motions along a return path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}

open scoped Matrix
variable {B T U : Sheet k}

namespace Route
variable (F : Route B T c h)


def back (B T : Sheet k) (c h : ℝ) := T.decode (chartOn B.put c h)

theorem formula (p : T.Points) : back B T c h p =
    B.put (c*(T.read p).1) (h*(T.read p).2) := rfl

theorem decode_meas {Y X : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : ℝ → ℝ → X} {f : Y → ℝ × ℝ} (u v : ℝ)
    (hm : Measurable (fun p : ℝ × ℝ ↦ P p.1 p.2)) (hf : Measurable f) :
    Measurable (fun y ↦ P (u*(f y).1) (v*(f y).2)) :=
  hm.comp ((measurable_const.mul hf.fst).prodMk (measurable_const.mul hf.snd))

theorem measurable : Measurable (back B T c h) :=
  decode_meas (P:=B.put) c h B.mput T.read_meas

include F
theorem on_put {x : ℝ} (hx : x ∈ Ico 0 T.W) (y : ℝ) :
    back B T c h (T.put x y) = B.put (c*x) (h*y) := by
  obtain ⟨_,_,_,he⟩ := F.transported
  exact T.draw_put he hx y

theorem horizontal (t : ℝ) (q : T.Points) :
    back B T c h (T.H.move t q) = B.H.move (c*t) (back B T c h q) := by
  obtain ⟨_,hd,hs,he⟩ := F.transported
  exact T.horizontal he hd hs t q

theorem vertical (t : ℝ) (q : T.Points) :
    back B T c h (T.V.move t q) = B.V.move (h*t) (back B T c h q) := by
  obtain ⟨i,x,hx,y,_,rfl⟩ := T.full q
  rw [T.up,F.on_put (T.inside hx),F.on_put (T.inside hx),B.up,mul_add h]

end Route

end Fabric

end PMix.Fixed
