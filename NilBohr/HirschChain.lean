module

public import NilBohr.HirschBound

/-!
# Finite cyclic refinements for finitely generated nilpotent groups

If finite sets S and T generate one layer and the whole group,
respectively, the commutators [S,T] generate the next layer. To see
this, kill both those commutators and the layer below. In the resulting
quotient the image of S is central, as is the image of the current layer.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Hirsch

open Function Subgroup Malcev
open scoped commutatorElement

variable {G : Type} [Group G]

theorem normal_between {i : ℕ} {B : Subgroup G} (h : L G (i+1) ≤ B)
    (h' : B ≤ L G i) : B.Normal :=
  commutator_top_right_le_iff.mp ((commutator_mono h' le_rfl).trans h)

private theorem generates_next {i : ℕ} {S T : Set G}
    (hS : closure S ⊔ L G (i+1) = L G i) (hT : closure T = ⊤) :
    closure ((fun p : G × G => ⁅p.1,p.2⁆) '' (S ×ˢ T)) ⊔ L G (i+2) = L G (i+1) := by
  let U := (fun p : G × G => ⁅p.1,p.2⁆) '' (S ×ˢ T)
  let N := closure U ⊔ L G (i+2)
  have hU : closure U ≤ L G (i+1) := by
    apply (closure_le _).mpr
    rintro _ ⟨⟨a,b⟩,⟨ha,_⟩,rfl⟩
    have ha' : a ∈ L G i := (show closure S ≤ L G i from le_sup_left.trans hS.le)
      (subset_closure ha)
    exact commutator_mem_commutator ha' (mem_top b)
  have hN : N ≤ L G (i+1) :=
    sup_le hU ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ _))
  have : N.Normal := normal_between le_sup_right hN
  let q := QuotientGroup.mk' N
  have center_of {x : G} (h : ∀ t ∈ T, ⁅x,t⁆ ∈ N) : q x ∈ center (G ⧸ N) := by
    have ht : closure (q '' T) = ⊤ := by
      rw [← MonoidHom.map_closure, hT, Subgroup.map_top]
      exact q.range_eq_top_of_surjective (QuotientGroup.mk'_surjective N)
    rw [← centralizer_univ, ← coe_top, ← ht, centralizer_closure]
    apply mem_centralizer_iff_commutator_eq_one'.mpr
    rintro _ ⟨t,ht,rfl⟩
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h _ ht)
  have low : L G i ≤ (center (G ⧸ N)).comap q := by
    rw [← hS]
    apply sup_le
    · apply (closure_le _).mpr
      intro x hx
      exact center_of fun t ht => (show closure U ≤ N from le_sup_left)
        (subset_closure ⟨(x,t),⟨hx,ht⟩,rfl⟩)
    · intro x hx
      exact center_of fun t _ => (show L G (i+2) ≤ N from le_sup_right)
        (commutator_mem_commutator hx (mem_top t))
  refine le_antisymm hN (commutator_le.mpr ?_)
  intro a ha b _
  apply (QuotientGroup.eq_one_iff ⁅a,b⁆).mp
  change q ⁅a,b⁆ = 1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  have hqa : q a ∈ center (G ⧸ N) := low ha
  exact (mem_center_iff.mp hqa (q b)).symm

theorem layer_generators (G : Type) [Group G] [Group.FG G] (i : ℕ) :
    ∃ S : Set G, S.Finite ∧ closure S ⊔ L G (i+1) = L G i := by
  obtain ⟨T,hT,hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  induction i with
  | zero => exact ⟨T,hf,by rw [hT,top_sup_eq]; rfl⟩
  | succ i ih =>
    obtain ⟨S,hs,hS⟩ := ih
    exact ⟨_,(hs.prod hf).image _,generates_next hS hT⟩

theorem refine_layer {i : ℕ} (hl : ∃ l, Chain (L G (i+1)) l)
    (S : Set G) (hs : S.Finite) (hm : closure S ⊔ L G (i+1) ≤ L G i) :
    ∃ l, Chain (closure S ⊔ L G (i+1)) l := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simpa only [Subgroup.closure_empty,bot_sup_eq] using hl
  | @insert x S _ _ ih =>
    have he : closure (insert x S) ⊔ L G (i+1) =
        zpowers x ⊔ (closure S ⊔ L G (i+1)) := by
      rw [zpowers_eq_closure,← sup_assoc,← Subgroup.closure_union, Set.singleton_union]
    rw [he] at hm ⊢
    have hm' := le_trans le_sup_right hm
    obtain ⟨l,hl⟩ := ih hm'
    exact ⟨_,hl.step (normal_between le_sup_right hm') x⟩

theorem cyclic_refinement (G : Type) [Group G] [Group.FG G] [Group.IsNilpotent G] :
    ∃ l, Chain (⊤ : Subgroup G) l := by
  obtain ⟨d,hd⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  have go (k i : ℕ) (he : i + k = d) : ∃ l, Chain (L G i) l := by
    induction k generalizing i with
    | zero =>
      have hi : L G i = ⊥ := by rw [show i = d by omega]; exact hd
      rw [hi]
      exact ⟨_,.bot⟩
    | succ k ih =>
      obtain ⟨S,hs,hS⟩ := layer_generators G i
      have h' := refine_layer (ih (i+1) (by omega)) S hs hS.le
      rwa [hS] at h'
  exact go d 0 (zero_add d)

/-- The length of any sequence of successive infinite cyclic quotients
is bounded independently of the chosen epimorphisms. -/
theorem bounded (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] :
    ∃ n : ℕ, Bound Γ n := by
  obtain ⟨l,h⟩ := cyclic_refinement Γ
  exact ⟨_,bound_of_chain h (MonoidHom.id Γ) injective_id le_rfl⟩

end NilBohr.Hirsch
