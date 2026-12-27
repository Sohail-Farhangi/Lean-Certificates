module
public import Revision.USProof
public import Revision.UNScale

/-! Compact matrix groups have no small subgroups modulo a closed normal subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {K E : Type} [Group K] [TopologicalSpace K] [CompactSpace K]
    [NormedRing E] [NormedAlgebra ℝ E] [ProperSpace E]

theorem unitary_nss (F : K →* E) (hf : Continuous F) (hinj : Injective F)
    (hu : ∀ k, ‖F k‖ ≤ 1) : NormalNSS K := by
  intro N hc hN
  obtain ⟨ε,hε,hgap⟩ := LinearTests.gap (F '' (N : Set K))
  let U := ⋃ z : N, {x : K | ‖F x-F z.val‖ < ε}
  have ho : IsOpen U := isOpen_iUnion fun z =>
    isOpen_lt (hf.sub continuous_const).norm continuous_const
  refine ⟨U,ho,fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩,?_⟩
  · change ‖F x-F x‖ < ε
    simpa using hε
  intro V hv y hy
  obtain ⟨n,hn,hmin⟩ := hc.isCompact.exists_isMinOn (show (N : Set K).Nonempty from ⟨1,N.one_mem⟩)
    (show ContinuousOn (fun n => ‖F y - F n‖) (N:Set K) from (continuous_const.sub hf).norm.continuousOn)
  let x := y*n⁻¹
  have hy' : x*n = y := inv_mul_cancel_right _ _
  have hle (a b g : K) : ‖F (a*g)-F (b*g)‖ ≤ ‖F a-F b‖ := by
    rw [map_mul,map_mul,← sub_mul]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hu _))
  have he : ‖F x-1‖ ≤ ‖F y-F n‖ := by
    simpa [x] using hle y n n⁻¹
  obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (hv hy)
  have hsmall : ‖F x-1‖ < ε := lt_of_le_of_lt (he.trans (hmin w.property)) hw
  have hnear : ∀ z ∈ F '' (N:Set K), ‖F x-1‖ ≤ ‖F x-z‖ := by
    rintro _ ⟨z,hz,rfl⟩
    have hh := hle x z n
    rw [hy'] at hh
    exact (he.trans (hmin (N.mul_mem hz hn))).trans hh
  have hpow (m : ℕ) : ∃ z ∈ F '' (N:Set K), ‖F x ^ m - z‖ < ε := by
    have hx : x ∈ V ⊔ N := Subgroup.mem_sup_of_normal_right.mpr
      ⟨y,hy,_,N.inv_mem hn,rfl⟩
    obtain ⟨v,hv',u,hu',he'⟩ := Subgroup.mem_sup_of_normal_right.mp
      ((V ⊔ N).pow_mem hx m)
    obtain ⟨w,hw'⟩ := Set.mem_iUnion.mp (hv hv')
    refine ⟨_,⟨_,N.mul_mem w.property hu',rfl⟩,?_⟩
    rw [← map_pow,← he']
    exact (hle v w.val u).trans_lt hw'
  have h1 : F x = 1 := hgap _ (fun m => by rw [← map_pow]; exact hu _)
    hsmall hnear hpow
  have hx : x = 1 := hinj (h1.trans (map_one _).symm)
  rw [← hy',hx,one_mul]
  exact hn


variable [T2Space K] [IsTopologicalGroup K] [SecondCountableTopology K]
    {Z : Process} (α : Cocycle Z K) (A : Register)
variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
  {T : G} {φ : D →* G} (C : Corner T Z φ)

theorem equation16_5 (F : K →* E) (hf : Continuous F) (hinj : Injective F)
    (hu : ∀ k, ‖F k‖ ≤ 1) (x : C.Point) :
    turn A x.p (α.layer A C 1) = α.layer A C 1 ∧
    ∀ᶠ t in baseF x.p, Carries (α.seed A C) (α.seed A C) (A.changeRows t) :=
  α.fixed_subgroup A C (unitary_nss F hf hinj hu) x

end Stability

end RegisterAction

end Katznelson.Lifting
end
