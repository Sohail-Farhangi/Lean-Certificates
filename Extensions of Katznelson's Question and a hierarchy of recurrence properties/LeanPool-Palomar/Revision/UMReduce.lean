module
public import Revision.UMTiny
public import Revision.UMRoot
public import Revision.UMClasses

/-! Finiteness and rigidity of the bounded-order part of the compact group quotient. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
open Curves NormedSpace
variable {A : Register} {K E : Type} [Group K] [MetricSpace K] [NormedRing E]
    [NormedAlgebra ℝ E] [CompleteSpace E] [CompactSpace K] [IsTopologicalGroup K]
    (P : Pack A K) (ρ : Model K E)
variable [FiniteDimensional ℝ E]

variable [ProperSpace E]
include ρ

omit [IsTopologicalGroup K] in
theorem no_torsion (m : ℕ) (hm : 0 < m) : NoTorsionNear P m := by
  obtain ⟨F,hf,hd⟩ := determining P (unitary_nss ρ.rep ρ.cont ρ.faith ρ.unitary)
  let _ : Fintype F := hf.fintype
  let B := ρ.matrix P.H P.closed F
  filter_upwards [(obs ρ F).eventually (B.tiny m hm)] with x hx hL hm'
  have ht : (fun i : F => ρ.rep (x i.val))^m ∈ B.S := by
    refine ⟨⟨x^m,hm'⟩,funext fun i => ?_⟩
    change ρ.rep ((x^m) i.val) = _
    rw [Pi.pow_apply,map_pow,Pi.pow_apply]
  obtain ⟨y,he⟩ := hx ht
  exact from_window P hd hL ⟨y.val,y.property,fun i hi =>
    ρ.faith (congrFun he (⟨i,hi⟩ : F)).symm⟩

theorem central_near : CentralNear P := by
  filter_upwards [near_exp P ρ] with x hx hL
  obtain ⟨v,hv,y,_,he,hr⟩ := hx hL
  obtain ⟨z,hz,hc,hy,_⟩ := central_root P ρ hv he 1 Nat.one_pos
  rw [pow_one] at hy
  exact ⟨z,hz,hc,hr.trans hy⟩

theorem torsion_fixed {p : Ultra} (hp : baseF p ≤ around)
    (ht : ∀ᶠ t in baseF p, Carries P P (A.changeRows t))
    {x : Array A K} (hx : x ∈ L P) (m : ℕ) (hm : 0 < m) (hx' : x^m ∈ P.H) :
    Fixes P p x := by
  obtain ⟨S,hs,he⟩ := finite_classes P (central_near P ρ) (no_torsion P ρ m hm)
  apply fix_of_event P
  apply finite_orbit hp ht hs
  filter_upwards [ht] with t hc
  apply he _ (moved P hx hc)
  have hh : (twist A t x)^m = (x^m) ∘ A.changeRows t := by
    ext1 r
    rw [Pi.pow_apply,Function.comp_apply,Pi.pow_apply]; rfl
  change (twist A t x)^m ∈ P.H
  rw [hh]
  exact (hc _).mp hx'


end Stability

end RegisterAction

end Katznelson.Lifting
end
