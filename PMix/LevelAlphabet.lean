module

public import PMix.LevelCost
public import PMix.StampStill
public import PMix.FloorChannels
public import PMix.WaveGrouped

/-! # The exact finite alphabet of differences for a pair of scans -/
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


def alphabet {x h : Row (n+2)} {σ : ℝ} (V : Stage x h σ) : Finset ℤ :=
  Finset.univ.image (fun y : V.Floors × V.Floors ↦ (y.2.2.val : ℤ) - (y.1.2.val : ℤ))

def oldGap (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) :=
  levelDiff U ω j ∘ observe U ω j k

include A in
theorem oldGap_meas (j k : ℕ) : Measurable (oldGap U ω j k) :=
  measurable_const.mul ((A.obs_mp j k).measurable.snd.snd.sub
    (A.obs_mp j k).measurable.fst.snd)

theorem oldGap_eq {k : ℕ}
    (hr : r < A.chain.clock j I) (hl : l < A.chain.clock j K)
    (h₁ : p.1 ∈ (U.stage ω j).floorSet I r)
    (h₂ : (climb (U.family.parameter ω) k p.1) ∈ (U.stage ω j).floorSet K l)
    (hz : p.2 ∈ Ico (0:ℝ) 1) :
    oldGap U ω j k p = (l:ℝ)-r := by
  have a := (U.stage ω j).scan_floor (p := p) (U.family.normalized ω) (A.scale_pos j)
    hr h₁ hz
  have b := (U.stage ω j).scan_floor (p := toss (U.family.parameter ω) k p)
    (U.family.normalized ω) (A.scale_pos j) hl h₂ hz
  unfold oldGap
  simp only [Function.comp_apply,levelDiff,gapY,observe,mul_sub]
  change U.scaleAt ω j * ((U.stage ω j).scan (toss (U.family.parameter ω) k p)).2 -
    U.scaleAt ω j * ((U.stage ω j).scan p).2 = _
  exact (congrArg₂ (· - ·) b.2 a.2).trans (add_sub_add_right_eq_sub _ _ _)

include A in
theorem oldGap_mem (j k : ℕ) (hp : p ∈ squareUnit) :
    ∃ d ∈ alphabet (U.stage ω j), oldGap U ω j k p = d := by
  let V := U.stage ω j
  have hx := U.family.normalized ω
  obtain ⟨i,r,hr,hi⟩ := V.located hx hp
  obtain ⟨a,l,hl,ha⟩ := V.located hx (toss_into hx k hp)
  refine ⟨(l:ℤ)-r,Finset.mem_image.mpr ⟨(⟨i,r,hr⟩,⟨a,l,hl⟩),Finset.mem_univ _,rfl⟩,?_⟩
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact A.oldGap_eq (I := i) (K := a) hr hl hi ha hp.2

end Admitted
end PMix.Reversal.Atlas
