module

public import PCoeff.ClockAttain
public import PCoeff.GuardExclusion

/-! # Repeated guarded words give arbitrarily late near returns -/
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


variable {ξ : ℕ → Gaps r A J} {X : ℕ → Space k} {u : ℝ}

include C hs in
theorem guard_realize (hp : p.Valid) (ha : Absolute p) (hy : Normalized y)
    (ht : Travel r A J ξ X) (hh : History p r y (X 0))
    (w : Block r A J n) (hw : guard u w) (hr : ∃ᶠ j in atTop, tail ξ j n = w)
    {e : ℝ} (he' : 0 < e) (m : ℕ) :
    ∃ q ≥ m, 1-u ≤ μ.real (nearSet (p.iet y) q e) := by
  have : NeZero k := C.ne
  obtain ⟨l,hl,he⟩ := hh
  obtain ⟨b,hb,hb',D,h⟩ := hw
  obtain ⟨z,hz⟩ := source_exists C hs
  obtain ⟨d,hd,hd'⟩ := roll_start C hs l hz
  have hk := tendsto_pow_atTop_atTop_of_one_lt C.large
  obtain ⟨j,hw',hj,hj',hu'⟩ := (hr.and_eventually
    ((hk.eventually (eventually_ge_atTop (m:ℝ))).and
    ((hk.eventually (eventually_ge_atTop e⁻¹)).and (upper_margin hb _ (shrink_mem C) d)))).exists
  let f := tail ξ 0 j
  have hf := hl.append (C.loop f)
  obtain ⟨s,hs',hsx⟩ := ht.physical C hl he j
  have hh : X j ∈ tile w := hw' ▸ ht.inside C j n
  obtain ⟨v',hv',hn,E,hE,hbE⟩ :=
    h _ hh _ (reverse_range C hs f hz).1 s hs'
  have h₁ : ∀ i, (s • X j) i ≤ e := fun i ↦
    width_bound hf hsx hy i (le_trans hj' (tick_min C l f i)) he'
  have h₂ : ∀ i, m ≤ (Rauzy.itinerary (l++spell f) i).length := by
    intro i
    have hle : (m:ℝ) ≤ tick (l++spell f) i := le_trans hj (tick_min C l f i)
    rw [tick_eq] at hle
    exact_mod_cast hle
  obtain ⟨q,hq,h₃⟩ := ha.hit hp hf hsx hy h₁ m h₂ hn hE
  have h₄ := transfer hf hsx hy (hd' j f) hb'.le hbE
  have hpos : 0 < 1+shrink J^j*d := by
    have hρ := (shrink_mem C).1
    positivity
  exact ⟨q,hq,(lt_of_mul_lt_mul_left (hu'.trans_le h₄) hpos.le).le.trans h₃⟩

end Return

end PMix.Fixed
