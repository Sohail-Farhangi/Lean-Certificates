module

public import PCoeff.AbsoluteIntegral
public import PCoeff.ClockAbsolute
public import PMix.Primitive

/-! # Horizontal lattice and primitive initial clocks on the quotient -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)


def Basic (p : Rows (Fin k)) (x : Fin k → ℝ) := ∀ y, height p y = 0 → x ⬝ᵥ y = 0

theorem factor (h : Basic p x) : (x ᵥ* B.inc) ᵥ* B.cut = x := by
  funext i
  have he : height p (B.proj (Pi.single i 1) - Pi.single i 1) = 0 :=
    (map_sub (row p) _ _).trans (sub_eq_zero.mpr (B.projects _))
  have hh := h _ he
  rw [dotProduct_sub,← B.restore,dotProduct_mulVec,dotProduct_mulVec,
    dotProduct_single_one,dotProduct_single_one] at hh
  exact sub_eq_zero.mp hh

theorem primitive (hp : p.Valid) (h : Basic p x) (hx : Primitive x) :
    Primitive (x ᵥ* B.inc) := by
  refine ⟨B.grid_inc hx.1,fun a ha ↦ hx.2 a ?_⟩
  have he := (B.grid_lift hp _).mpr ha
  rwa [smul_vecMul,B.factor h] at he

theorem primitive_clock [NeZero k] (hp : p.Valid) (ha : Clock.Absolute q)
    (hq : q.Valid) (h : Walk q l p) : Primitive (Clock.tick l ᵥ* B.inc) :=
  B.primitive hp (fun _ hz ↦ ha.kills h hq hz) ((primitive_one (k:=k)).after h.lattice)

end Frame

end Absolute

end PMix.Fixed
