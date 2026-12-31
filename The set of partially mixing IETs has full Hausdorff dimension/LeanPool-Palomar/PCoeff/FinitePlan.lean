module

public import PCoeff.HitWeight
public import PCoeff.SharedStop
public import PCoeff.SampleDim

/-! # Data at one finite resolution of the scheduled model -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}


/-- N is the maximum prefix length. The full list leaves enough
untouched entries on the right even at the last possible cut. -/
structure Plan [DecidableEq ι] [Fintype ι] (A : Charts G d) (D : ι → Site α)
    (l : List ι) (N n : ℕ) (W B E p L : ℝ) where
  loss : ι → ℝ
  price : Tariff D G p loss
  gap : Gap A D W B
  distinct : l.Nodup
  stop : N ≤ l.length
  extra : L*n ≤ ((l.length-N:ℕ):ℝ)
  long : (n:ℝ)/2 ≤ N*G.z
  shift : W < (n:ℝ)/2
  nn : 0 ≤ W
  bn : 0 ≤ B
  bounded : ∀ i, ((D i).len:ℝ) ≤ B
  slow : Tilt G L p
  time : 8*log 2*((d-1:ℕ):ℝ) ≤ L
  fastF : A.F.fast L
  fastR : A.R.fast L
  forward : base A.F p B * exp (∑ i, loss i) ≤ E
  reverse : base A.R p B * exp (∑ i, loss i) ≤ E
  charge : exp (∑ i, loss i) * exp (p*W) ≤ E

namespace Plan
variable [DecidableEq ι] [Fintype ι] {A} {N : ℕ} {W B E L : ℝ}
variable (T : Plan A D l N n W B E p L)

include T in
theorem lengths (k : Fin N) :
    L*n ≤ depth D (l.drop (k.val+1)) ∧
    L*n ≤ depth D (l.drop (k.val+1) ++ l.take (k.val+1)) := by
  have h : L*n ≤ ((depth D (l.drop (k.val+1))):ℝ) := by
    apply T.extra.trans
    apply Nat.cast_le.mpr
    refine le_trans ?_ (steps D _)
    rw [List.length_drop]
    omega
  refine ⟨h,h.trans (Nat.cast_le.mpr ?_)⟩
  rw [depth_add]
  omega

include T in
theorem split (k : Fin N) :
    (l.take (k.val+1)).Nodup ∧ (l.drop (k.val+1)).Nodup ∧
      (l.drop (k.val+1) ++ l.take (k.val+1)).Nodup := by
  have hh : (l.take (k.val+1) ++ l.drop (k.val+1)).Nodup := by
    rw [List.take_append_drop]
    exact T.distinct
  exact ⟨(List.nodup_append.mp hh).1,(List.nodup_append.mp hh).2.1,
    List.nodup_append_comm.mp hh⟩

end Plan

end Charts

end Radial

end PMix.Fixed
