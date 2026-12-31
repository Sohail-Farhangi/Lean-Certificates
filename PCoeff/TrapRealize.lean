module

public import PCoeff.TrapCost

/-! # A tuned central bridge with every required normal avoided -/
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

variable {J b : ℕ}


variable (P' : ∀ j, Representatives W C j)

theorem small_events (ht : 0 < T) (hR : 0 < R) (hs : Schedule C L T J n)
    (hc : CheapTests W c R) :
    SmallEvents Q.μ Q.ν (Z.score (m*u) u) (fun j ↦ event (Z.center m) (P' j) c) := by
  obtain ⟨M,hM,he⟩ := uniform_tests Q c ht
  refine ⟨_,allowance_nn Q hM hR,?_⟩
  filter_upwards [he] with j hj
  refine ⟨event_open _ _ _,?_⟩
  filter_upwards [eventually_ge_atTop (J*n*j)] with b hb
  exact mass_event Q (P' j) hM hR hs hc hb hj

include Q P' in
theorem realize (ht : 0 < T) (hR : 0 < R) (hs : Schedule C L T J n)
    (hc : CheapTests W c R) :
    ∃ x ∈ W.points false, ∃ y ∈ W.points true,
      Exact (Z.center m) x y u ∧ W.Avoid (Z.center m) x y c (T/2) := by
  obtain ⟨x,hx,y,hy,he,hg⟩ := sieve Q.left Q.right Q.charge Q.pos
    (small_events Q P' ht hR hs hc)
  obtain ⟨s,hs',v,hv,rfl⟩ := mem_rays.mp (Q.hx hx)
  obtain ⟨t,ht',w,hw,rfl⟩ := mem_rays.mp (Q.hy hy)
  exact ⟨v,hv,w,hw,Q.exact_of v hv w hw s hs' t ht' hx he,miss P' _ hs' ht' hg⟩

end Bridge

end Mosaic

end PMix.Fixed
