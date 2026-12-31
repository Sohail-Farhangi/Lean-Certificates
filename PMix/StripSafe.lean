module

public import PMix.StripOccupied
public import PMix.StripArea

/-! # From real clearance to simultaneous validity at every integer level -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Reversal.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


variable {A}

theorem Seated.valid_all {d : ℤ} (h : A.Seated j m I K r d p)
    (hp : p ∈ squareUnit) (hr : r ∈ levels (U.scaleAt ω j) α β)
    (hn : readWeight U ω j m (tintNow U ω I K N α β j) p ≠ 0) :
    ∀ l ∈ levels (U.scaleAt ω j) α β, 0 ≤ d+l ∧ (d+l).toNat < A.chain.clock j K := by
  rw [h.tint hp hr] at hn
  obtain ⟨_,h₀,h₁⟩ := shade_safe hn
  let S := U.scaleAt ω j
  let z := displacement (observe U ω j m p)
  have hs : 0 < S := A.scale_pos j
  have he : (d:ℝ)/S = z.2 := (div_eq_iff hs.ne').mpr (by
    rw [mul_comm]; exact (h.diff hp).symm)
  intro l hl
  obtain ⟨ha,hb⟩ := (levels_iff hs).mp hl
  have hq : (↑(d+(l:ℤ)):ℝ)/S = (l:ℝ)/S + z.2 := by
    rw [Int.cast_add,Int.cast_natCast,add_div,he,add_comm]
  have hlow : 0 ≤ (↑(d+(l:ℤ)):ℝ)/S := by
    rw [hq]
    exact h₀.le.trans (add_le_add_left ha _)
  have hpos : 0 ≤ d+(l:ℤ) := by
    have hp' : 0 ≤ (↑(d+(l:ℤ)):ℝ) := by
      simpa only [zero_mul] using (le_div_iff₀ hs).mp hlow
    exact_mod_cast hp'
  refine ⟨hpos,A.less_roof.mp ?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hpos]
  exact hq.trans_lt ((add_lt_add_left hb _).trans h₁)

variable (A)

theorem tint_uniform (I K : Fin (n+2)) (N m : ℕ)
    (h : ∀ r ∈ levels (U.scaleAt ω j) α β, r < A.chain.clock j I) :
    A.UniformStrip j m I K (levels (U.scaleAt ω j) α β) (tintNow U ω I K N α β j) where
  bounded := tinted_mask (msampleY _) _ _ _ _ _ _ _
  inside := h
  support p hp hn := by
    obtain ⟨r,hr,d,hc⟩ := A.seat_tint hp hn
    exact ⟨r,hr,d,hc,hc.valid_all hp hr hn⟩
  same hp hq hr hl hc hd he := by rw [hc.tint hp hr,hd.tint hq hl,he]

end Admitted
end PMix.Reversal.Atlas
