module

public import PCoeff.OakPay
public import PCoeff.OakWhole

/-! # The dynamical rank account works for every reversal of at least four intervals -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}


theorem Reflected.payment (hk : 4 ≤ k) (hp : Standard p) (hr : p.bottom = p.top.reverse)
    (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (hd : 0 < d) : ∃ w, Payable p x d w := by
  obtain ⟨w,ht,hw⟩ := Reflected.scale hp hr
  refine ⟨w,?_⟩
  intro a b n l m f g i ha h₁ h₂ hv hu he hm
  have hg := same_jump hv
  obtain ⟨h₀,h₃⟩ := both hp hx hi hz ha hd h₁ h₂ hg (roof_eq hp.1 hv z).symm hu he hm
  have ha' := (hp.1.iet_mapsTo hx).iterate n ha
  rw [h₁.endpt] at ha'
  obtain ⟨U,V,hU,hV,hM,hN,hv',hS⟩ := bridge hp.1 hx hi hz ha hd h₁ h₂ hv hm
  have hh : position p.top (g-f) w = (l:ℝ)-n := by
    simp only [hw _ hv,Pi.sub_apply,Finset.sum_sub_distrib,Run.total' h₂,Run.total' h₁]
  have hlen : (V.length:ℝ) - U.length = position p.top (g-f) w := by
    have hu' := congrArg (fun v ↦ ∑ i : Fin k, v i) hv'
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,Prism.Hinge.Ink.total,Run.total' h₁,
      Run.total' h₂] at hu'
    exact hu'.trans hh.symm
  rw [← hh] at hS
  refine combine_bridge (h₀.floor hp hx ha hd h₁ h₂ hg hu he ht hv)
    (h₃.floor hp hx ha hd h₁ h₂ hg hu he ht hv) ?_ ?_ ?_
  · rw [hh]
    exact (show Whole (l:ℝ) from ⟨l,by simp⟩).sub ⟨n,by simp⟩
  · rw [← hS]
    exact (skew_whole hp.1 hx (orbit_inj hp.1 hx hi hz ha') hV).sub
      (skew_whole hp.1 hx (orbit_inj hp.1 hx hi hz ha) hU)
  intro hg'
  rw [← hS]
  exact PrismPair.Loom.RowArc.obstruction hk hp hx hr hi hz ha ha' hd hU hV hM hN
    (by rwa [hv']) hu he (by rwa [hlen])

end Loft
end Relay
end RankBand
end PMix.Fixed
