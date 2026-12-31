module

public import PCoeff.WingJoin

/-! # Transferring sign and growth bounds to ordinary chronological blocks -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix

theorem prod_add (Y : ℤ → Box S) (s : ℤ) (m j : ℕ) :
    prod Y s (m+j) = prod Y s m * prod Y (s+m) j := by
  simp only [prod,clip_add,multiply_append]

theorem quality (h : W.Joined Y) (hs : Ordinary s m) (hm : W.N ≤ m) :
    exp (m*T) < second (prod Y s m) ∧
      ∀ v, Grid v → v ≠ 0 → ‖v‖ ≤ cutoff W.test.c m → Signed (prod Y s m *ᵥ v) := by
  obtain ⟨b,ω,hω,j,hj⟩ := W.outside h hs
  have ht := W.clear b ω hω m hm j
  have he : prod Y s m = multiply (S.base.bundle W.item) (readWord b (Window.segment ω j m)) := by
    rw [prod,hj,multiply,List.map_map]
    rfl
  rw [he]
  exact ⟨ht.2,fun v hv hn hv' ↦ Classical.byContradiction fun hd ↦ ht.1.2 ⟨v,hv,hn,hv',hd⟩⟩

theorem sign (h : W.Joined Y) {v : Row S.base.dim} (hg : Grid v) (hv : v ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ s : ℤ, Ordinary s m → Signed (prod Y s m *ᵥ v) := by
  filter_upwards [eventually_ge_atTop W.N,
    (cutoff_top W.test.pos).eventually (eventually_ge_atTop ‖v‖)] with m hm hv' s hs
  exact (W.quality h hs hm).2 _ hg hv hv'

end Wings

end Thread

end PMix.Fixed
