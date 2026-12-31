module

public import PCoeff.LateGuards

/-! # Exact-level target detections suffice for the rigidity coefficient -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}

variable (hb : Bent r) (hw : Swept r A)

open PMix.Fixed.Pencil

variable {x' y' : Space k} {e E D : ℝ}

variable {V : Block r A J n} {R : ℝ}

open Radial.Plant Beds
variable (Y : ℤ → Bundle (Gaps r A J)) {u' : ℝ}


def Caught (u : ℝ) :=
  ∃ (H : Block r A J 1) (x y f : Space k), x ∈ slice J ∧ y ∈ source r A ∧
    Wins H u x y f ∧ ∀ N : ℕ, ∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ ∃ w : Block r A J n,
      ∃ V : Block r A J m, x ∈ tile V ∧ y ∈ reverseTile w ∧ ∃ l j,
        patch Y l j = List.ofFn (Fin.append (Fin.append w H) V)

include C M hs hc hb hw in
theorem caught_aim : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ Y : ℤ → Bundle (Gaps r A J),
    Caught Y u → Aim Y u := by
  have : NeZero k := C.ne
  obtain ⟨δ,hd,hδ⟩ := C.right.slice_floor C.rp
  have hA := Speed.length_pos A
  have h₀ : (0:ℝ) < (δ^2/2) / Speed.length A := by positivity
  filter_upwards [unit_small,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds h₀)] with u hu ht Y h
  obtain ⟨H,x,y,f,hx,hy,hh,hp⟩ := h
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hu.2),eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht)]
    with v (hv : u < v) hv₁ hv₂
  obtain ⟨hm,hl⟩ := wins_up C hs hx hy hh hv
  obtain ⟨N,hN⟩ := guards_late C M hs hc hb hw hx hy hd hδ ⟨hu.1.trans hv,hv₁⟩
    ((mul_comm _ _).le.trans ((lt_div_iff₀ hA).mp hv₂).le) hm hl
  obtain ⟨n,m,hn,hm,w,V,h₁,h₂,l,j,hj⟩ := hp N
  exact ⟨l,j,_,_,hN n m hn hm w V h₁ h₂,hj⟩

end Return

end PMix.Fixed
