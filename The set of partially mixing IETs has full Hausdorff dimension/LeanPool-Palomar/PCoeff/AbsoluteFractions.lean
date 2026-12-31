module

public import PCoeff.AbsolutePrefixes

/-! # Integral heights split into an integral vector and a peripheral correction -/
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


def remainder (p : Rows (Fin k)) (x : Fin k → ℝ) (i : Fin k) :=
  Int.fract (position p.top x i + x i) - Int.fract (position p.top x i)

theorem remainder_zero (h : x i = 0) : remainder p x i = 0 := by simp [remainder,h]

theorem remainder_grid (p : Rows (Fin k)) (x : Fin k → ℝ) : Grid (x - remainder p x) := by
  refine ⟨fun i ↦ ⌊position p.top x i + x i⌋ - ⌊position p.top x i⌋,?_⟩
  funext i
  simp only [Pi.sub_apply,remainder,Int.fract,integerRow,Int.cast_sub]
  ring

theorem remainder_ker (hp : p.Valid) (h : Grid (height p x)) : height p (remainder p x) = 0 := by
  obtain ⟨v,hv⟩ := h
  have ht (i : Fin k) : position p.top x i = position p.bottom x i + v i := by
    have hi := congrFun hv i
    simp only [height_eq,Suspend.up,dn,integerRow] at hi
    linarith only [hi]
  have ht' (i) (hi : i ∈ p.top) := prefix_rule (x:=x) (y:=remainder p x) Int.fract 0 p.top hp.1
    (fun j _ ↦ by simp [remainder]) hi
  have hb (i) (hi : i ∈ p.bottom) := prefix_rule (x:=x) (y:=remainder p x) Int.fract 0 p.bottom hp.2.1
    (fun j _ ↦ by simp [remainder,ht,add_right_comm _ (v j:ℝ)]) hi
  funext i
  rw [height_eq,Suspend.up,dn,ht' i (hp.2.2 i).1,hb i (hp.2.2 i).2,zero_add,zero_add,ht,Int.fract_add_intCast]
  simp

end Absolute

end PMix.Fixed
