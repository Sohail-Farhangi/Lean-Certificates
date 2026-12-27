module
public import Revision.SemiHit
public import Revision.JCompact

/-! Separate an element from a closed subgroup by a continuous right-invariant scalar observation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [IsTopologicalGroup G]

theorem right_separator (H : Subgroup G) (hc : IsClosed (H : Set G))
    (p : G) (hp : p ∉ H) : ∃ f : C(G,ℝ), f 1 ≠ f p ∧
      ∀ x h, h ∈ H → f (x*h) = f x := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨g,hg,ho,_⟩ := exists_continuous_zero_one_of_isClosed hc
    (isClosed_singleton (x:=p)) (Set.disjoint_singleton_right.mpr hp)
  let u : C(G × H,ℝ) := ⟨fun z => g (z.1*z.2.val),
    g.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))⟩
  let F := u.curry
  have h (x : G) (k : H) : ‖F (x*k.val)‖ ≤ ‖F x‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro l
    change ‖g (x*k.val*l.val)‖ ≤ _
    rw [mul_assoc]
    exact (F x).norm_coe_le_norm (k*l)
  refine ⟨⟨fun x => ‖F x‖,F.continuous.norm⟩,?_,?_⟩
  · have h1 : F 1 = 0 := by
      ext x
      change g (1*x.val) = 0
      rw [one_mul]
      exact hg x.property
    intro he
    change ‖F 1‖ = ‖F p‖ at he
    have h2 := (F p).norm_coe_le_norm (1:H)
    change ‖g (p*1)‖ ≤ _ at h2
    rw [mul_one,show g p = 1 from ho (Set.mem_singleton p),norm_one,← he,h1,norm_zero] at h2
    exact (show (0:ℝ) < 1 by norm_num).not_ge h2
  · intro x k hk
    exact le_antisymm (h x ⟨k,hk⟩) (by simpa using h (x*k) (⟨k,hk⟩ : H)⁻¹)

end Katznelson.Hull
end
