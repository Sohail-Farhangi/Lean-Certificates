module
public import Revision.URotation

/-! All centered integer expressions simultaneously move each compact rotation by a small amount. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open Paper

theorem turns {f : Time} (hf : IntegralCentered f) (x : Torus)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ t in around, ‖f t • x‖ < ε := by
  obtain ⟨u,rfl⟩ : ∃ u : ℝ, (u : Torus) = x := QuotientAddGroup.mk_surjective _
  filter_upwards [(around_iff _).mpr (Witness.Near.test (hf.scale u) he)] with t ht
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,mul_comm,UnitAddCircle.norm_eq]
  exact (round_le _ _).trans_lt ht

theorem nearly {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (g : K) {U : Set K} (hu : U ∈ 𝓝 1) {f : Time}
    (hf : IntegralCentered f) : ∀ᶠ t in around, g^(f t) ∈ U := by
  obtain ⟨B,hB⟩ := placed_powers g hu
  filter_upwards [eventually_all.mpr (fun i => turns hf (B.α i) B.rad)] with t ht
  exact hB _ ht

theorem PlaceTime {G : Type} [Group G] [TopologicalSpace G] {T d : G}
    (h : Place T d) {U : Set G} (hu : U ∈ 𝓝 d)
    {W : Set ℤ} (hw : W ∈ around) (l : ℤ) :
    ∃ t : ℤ, l < t ∧ t ∈ W ∧ T^t ∈ U := by
  obtain ⟨n,hn,hu',hw'⟩ := h.phase_hit hu l.toNat (P:=fun t => t ∈ W) hw
  exact ⟨n,by omega,hw',by rwa [zpow_natCast]⟩

end Katznelson.Lifting
end
