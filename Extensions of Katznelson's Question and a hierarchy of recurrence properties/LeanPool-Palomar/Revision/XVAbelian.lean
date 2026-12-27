module
public import Revision.XVPhase
public import Revision.XVNet
public import Revision.XVCenter
public import Revision.XVSubstitute

/-! Substitutions drive all of the limit phases to the identity of a given central image. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [Right G]
    {g : R} {u : Filter ℤ}

variable {K : Type} [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K] [Right K]

theorem central_returns [u.NeBot] (hu : Good g u) (S : Tower G)
    (hg : 0 < g.natDegree) (hs : IsCoprime g (Polynomial.derivative g))
    {a : G} {z : R → G} (hz : Limits u a z)
    (π : G →* K) (H : Subgroup K) (hh : IsClosed (H : Set K))
    (hc : ∀ a ∈ H, ∀ b : K, Commute a b) (him : ∀ q, g ∣ q → π (z q) ∈ H) :
    ∃ w : Filter R, w.NeBot ∧ ∀ q, g ∣ q →
      Tendsto (fun b => π (z (q.comp (Additive.param g b)))) w (𝓝 1) := by
  let : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun x y => Subtype.ext ((hc _ x.property y.val).eq) }
  have : CompactSpace H := isCompact_iff_compactSpace.mp hh.isCompact
  have : IsTopologicalGroup H := center_topology H hh hc
  obtain ⟨L,hl,he⟩ := projection (Polynomial.ne_zero_of_natDegree_gt hg)
  let j : _root_.Additive H → K := fun b => b.toMul.val
  let p : R → _root_.Additive H := fun q => _root_.Additive.ofMul ⟨π (z (L q)),him _ (hl q)⟩
  have ji : Injective j := fun _ _ e => congrArg _root_.Additive.ofMul (Subtype.ext e)
  have j0 : j 0 = 1 := rfl
  have hj : ∀ x y, j (x-y) = j x * (j y)⁻¹ := by
    intro x y
    change (x.toMul / y.toMul).val = _
    rw [div_eq_mul_inv]
    rfl
  have hp := phase_fits hu S hz L hl π j ji j0 hj p (fun _ => rfl)
  have h0 : p 0 = 0 := by
    have h : z 0 = 1 := tendsto_nhds_unique (hz 0) (by simp [value_zero])
    apply ji
    change π (z (L 0)) = j 0
    rw [map_zero,h,map_one,j0]
  obtain ⟨w,hw,ht⟩ := substitutions hp h0 hg hs
  refine ⟨w,hw,fun q hq => ?_⟩
  have cj : Continuous j := continuous_subtype_val
  have h := (cj.tendsto 0).comp (ht q hq)
  rw [j0] at h
  refine h.congr' (Eventually.of_forall (fun b => ?_))
  change π (z (L (q.comp (Additive.param g b)))) = _
  rw [he _ (into (Additive.param_allowed g b) hq)]


end Katznelson.Layers
end
