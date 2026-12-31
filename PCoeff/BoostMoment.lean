module

public import PCoeff.BoostFinite

/-! # Moment estimate with a prescribed exponential rate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Matrix PMix.Window PMix.Tree PMix.Wedge Finset
open scoped Matrix
namespace PMix.Fixed.Boost

variable {k : ℕ} {δ ρ : ℝ} {ι η : Type*} [Fintype ι] [Fintype η]
  {A : ι → Square k} {D : η → Square k} (P : Dictionary ι) (Q : Dictionary η)
  (hp : 0 < ρ) (hl : ρ < 1)

open PMix.NegativeMoment Real

theorem Fast.moment {T : ℝ} (h : Wide A δ) (ht : 0 < T) (hf : Fast A δ T P) :
    ∃ (m : ℕ) (θ : ℝ), 0 < m ∧ 0 < θ ∧ ∀ j (x : Flag k δ),
      P.iid.ev j m (fun w ↦ exp (-θ * increment (multiply A w) x)) ≤
        exp (-θ * (m*T/4)) := by
  obtain ⟨m,hm,hn⟩ := ((Fast.finite P h ht hf).and (eventually_gt_atTop 0)).exists
  obtain ⟨B,_,hb⟩ := increment_bound h.adm
  let θ := cutoff (m*T/2) (m*B)
  have hv : 0 < θ := cutoff_pos (by positivity) _
  refine ⟨m,θ,hn,hv,fun j x ↦ ?_⟩
  have hs := P.iid.exp_bound _ (fun w hw ↦ (hb w x).trans_eq (by rw [hw])) (hm j x)
    hv.le (le_refl θ : θ ≤ cutoff (m*T/2) (m*B))
  apply hs.trans
  unfold NegativeMoment.factor
  linarith only [Real.add_one_le_exp (-θ * (m*T/4))]

end PMix.Fixed.Boost
