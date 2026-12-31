module

public import PCoeff.TourShear

/-! # A full bottom tour is a coordinate transvection -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Edge Suspend

variable (h : Axis p a b A B)

open PMix.Wedge Absolute.Frame
variable {m : ℕ} {t : ℝ}


theorem bottom_pairing (hp : p.Valid) (ht : p.top = A++i::V)
    (hb : p.bottom = B++[i]) (x : Row k) :
    pair (form p) (axis i) x = spanLen V x := by
  have hp0 := hp
  obtain ⟨h₁,h₂,h₃⟩ := hp
  have he := (spanLen_full h₁ (fun j ↦ (h₃ j).1) x).trans
    (spanLen_full h₂ (fun j ↦ (h₃ j).2) x).symm
  rw [ht] at h₁
  rw [hb] at h₂
  rw [ht,hb,spanLen_append,spanLen_append] at he
  simp only [spanLen,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at he
  rw [axis_pairing hp0,height_eq,Suspend.up,dn,ht,hb,
    position_at _ _ (show i ∉ A from fun h ↦ h₁.disjoint h List.mem_cons_self),
    position_at _ _ (show i ∉ B from fun h ↦ h₂.disjoint h List.mem_cons_self)]
  unfold spanLen
  linarith only [he]

theorem bottom_shear (hp : p.Valid) (ht : p.top = A++i::V)
    (hb : p.bottom = B++[i]) (g : growsAt p i V m l) :
    product ℝ l = bend (form p) (axis i) m := by
  apply cols_ext
  intro x
  rw [g.2,atom_axis,bend_column,bottom_pairing hp ht hb]

end Order

end PMix.Fixed
