module

public import PCoeff.TrapOpen

/-! # Avoidance of late events implies all future guards -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}

open PMix.Window.Gate
open Real (exp)
variable {H : ℤ → Box S} {β : ℝ}

variable {Z : Shaft S} {W : Wings S K L T n} {C : ℝ} (Q : Aligned Z W m u)
  (P : Representatives W C j)


variable (P' : ∀ j, Representatives W C j)

theorem event_mem (q : Box S) (hs : s ∈ Icc (1:ℝ) 2) (ht : t ∈ Icc (1:ℝ) 2)
    (h : W.Joined H) (hj : W.N ≤ j) (hx : point S.cut S.standard H 1 false = x)
    (hv : v₀ ∈ tests W H c j) (he : |entrance S q y ⬝ᵥ v₀| < exp (T/2*j)) :
    (s • x,t • y) ∈ event q P c := by
  obtain ⟨i,hi,hh⟩ := P.represents H h s (zero_lt_one.trans_le hs.1)
  have h' := orthogonal H hv hs
  rw [hx] at hi h'
  refine mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,mem_iUnion₂.mpr
    ⟨v₀,by rwa [← tests_eq W hh],⟨hi,?_⟩,bad_band W h hj hv ht he⟩⟩
  exact h'.trans_lt (by linarith only [coeff_pos S])

theorem miss (q : Box S) (hs : s ∈ Icc (1:ℝ) 2) (ht : t ∈ Icc (1:ℝ) 2)
    (he : ∀ᶠ j : ℕ in atTop, (s • x,t • y) ∉ event q (P' j) c) :
    W.Avoid q x y c (T/2) := by
  intro H h hx
  filter_upwards [he,eventually_ge_atTop W.N] with j he hj v hv
  exact le_of_not_gt fun hn ↦ he (event_mem (P' j) q hs ht h hj hx hv hn)

end Bridge

end Mosaic

end PMix.Fixed
