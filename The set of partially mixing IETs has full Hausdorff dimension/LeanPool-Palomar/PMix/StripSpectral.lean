module

public import PMix.StripOld

/-! # The spectral estimate on a single strip, in old coordinates -/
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


variable {m a s : ℕ} {R : Finset ℕ} {d : ℤ} {E : Set ℝ} {q : Plane}

namespace UniformStrip
variable {A} (h : A.UniformStrip j m I K R f)


variable {M : Fin (n+2)}

include h

theorem spectral (he : (A.chain.level j).Names (flag E))
    (hs : s ≤ j) (ha : a+1 < A.chain.clock s M) :
    ((U.stage ω (j+1)).width 0 * (R.card:ℝ) *
      (∫ p, readWeight U ω j m f p *
        checkOld U ω m E ((U.stage ω s).floorSet M a) ((U.stage ω s).floorSet M (a+1)) p
          ∂μ.prod μ))^2 ≤ energy U ω j m f ((U.stage ω s).floorSet M (a+1)) := by
  obtain ⟨c,hc⟩ := A.chain.copy_at j I 0
  obtain ⟨w,hw⟩ := A.chain.copy_at j K 0
  let W := (U.stage ω (j+1)).width 0
  let G := fun p ↦ W * ∑ r ∈ R, A.chain.trial E s M a j I K ⌊oldGap U ω j m p⌋ r
  let v := event (A.chain.plate E j I (j+1) 0 c R)
  have hv : ‖v‖ ≤ 1 := A.chain.plate_norm hc h.inside E
  have hh : ∀ p ∈ squareUnit, ∀ d : ℤ, oldGap U ω j m p = d →
      readWeight U ω j m f p ≠ 0 →
      (G p : ℂ) = matrixEntry (pullRep U ω) v (event ((U.stage ω s).floorSet M (a+1)))
        ((w:ℤ)-c+d) := by
    intro p hp d hd hn
    obtain ⟨r,_,e,hh,hf⟩ := h.support p hp hn
    have heq : d = e := Int.cast_injective (α := ℝ) (hd.symm.trans (hh.diff hp))
    subst e
    unfold G
    rw [hd,Int.floor_intCast]
    exact (A.chain.entry_plate hc hw ha hs E h.inside hf).symm
  have hz := A.old_bound j m h.bounded _ v hv ((w:ℤ)-c) G hh
  rw [mul_assoc,← h.mean_old he hs ha]
  refine le_trans (le_of_eq ?_) hz
  congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p ↦ mul_left_comm _ _ _)

end UniformStrip
end Admitted
end PMix.Reversal.Atlas
