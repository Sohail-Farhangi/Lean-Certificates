module

public import PCoeff.AbsoluteBasis

/-! # The coordinate section respects the integral lattice -/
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


theorem grid_position (hx : Grid x) (w : List (Fin k)) (i : Fin k) :
    ∃ a : ℤ, position w x i = a := by
  obtain ⟨b,rfl⟩ := hx
  induction w with
  | nil => exact ⟨0,by simp [position]⟩
  | cons j w ih =>
    by_cases h : i = j
    · exact ⟨0,by simp [position,h]⟩
    obtain ⟨t,ht⟩ := ih
    exact ⟨b j + t,by simp [position,h,ht,integerRow]⟩

theorem grid_height (p : Rows (Fin k)) (hx : Grid x) : Grid (height p x) := by
  choose a ha using grid_position hx p.top
  choose b hb using grid_position hx p.bottom
  exact ⟨fun i ↦ a i - b i,by ext; simp [height_eq,Suspend.up,dn,ha,hb,integerRow,sub_eq_add_neg]⟩

theorem grid_proj (hp : p.Valid) (hx : Grid x) : Grid (B.proj x) := by
  apply B.pure.grid hp (B.within x)
  rw [B.projects]
  exact grid_height p hx

end Frame

end Absolute

end PMix.Fixed
