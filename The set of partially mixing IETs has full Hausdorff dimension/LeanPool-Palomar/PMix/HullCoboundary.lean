module

public import PMix.HullCocycle

/-! # A large mean character is a genuine measurable coboundary -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


open Hull
variable {A : ℝ → X → ℂ} [IsProbabilityMeasure m]

def Coboundary (m : Measure X) (T : Motion X) (A : ℝ → X → ℂ) :=
  ∃ f, IsPhase f ∧ Fixed m (action T) A f

theorem Cocycle.coboundary (h : Cocycle T A)
    (hm : ∀ t, MeasurePreserving (T.move t) m m)
    (he : ErgodicLaw (action T) m)
    (hp : ∀ t, meanError m (A t) < 1/2) : Coboundary m T A := by
  by_contra hn
  have hv : ∀ g : X → ℂ, Measurable g → Fixed m (action T) A g → ∀ᵐ x ∂m, g x = 0 :=
    fun _ hg hi ↦ by_contra fun h' ↦ hn (unit_fixed he hm h.unit hg hi h')
  obtain ⟨f,hf,hl⟩ := small_or_fixed (h.admissible hm) hv (show (0:ℝ) < 1/2 by norm_num)
  have hu := h.positive hm hp hf 0
  have hz : act (action T) A 0 f = f := by
    funext x
    rw [act,action,h.zero,T.zero,one_mul]
  rw [hz] at hu
  have hi := hf.integrable (h.admissible hm)
  exact hl.not_ge (hu.trans (integral_mono hi.re hi.norm (fun x ↦ Complex.re_le_norm _)))

end PMix.Twist
