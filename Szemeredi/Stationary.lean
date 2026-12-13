module
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Stationary projections
Use a minimal closed left ideal in the operator image. This avoids taking a
strong limit of alternating projections. Only continuity of right translations
in the image is needed. For the graph operators one takes the semigroup with
operator composition, because the original map reverses multiplication.
-/
@[expose] public section
noncomputable section
open Set
namespace Szemeredi.Stationary
variable {M H : Type*} [Semigroup M] [TopologicalSpace M] [T2Space M]

theorem minimal_left [CompactSpace M] [Nonempty M] (hc : ∀ a : M, Continuous (· * a)) :
    ∃ e : M, e * e = e ∧ ∀ a : M, ∃ b : M, b * (a * e) = e := by
  let family : Set (Set M) :=
    {L | IsClosed L ∧ L.Nonempty ∧ ∀ a : M, ∀ b ∈ L, a * b ∈ L}
  have hmin : ∃ L, Minimal (· ∈ family) L := by
    apply zorn_superset
    intro c hs hh
    refine ⟨⋂₀ c, ⟨isClosed_sInter (fun _ h => (hs h).1), ?_, ?_⟩,
      fun _ h => sInter_subset_of_mem h⟩
    · rcases c.eq_empty_or_nonempty with rfl | hn
      · rw [sInter_empty]; exact univ_nonempty
      rw [sInter_eq_iInter]
      let := hn.coe_sort
      exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun i : c => i.val) (DirectedOn.directed_val (IsChain.directedOn hh.symm))
        (fun i => (hs i.property).2.1) (fun i => (hs i.property).1.isCompact)
        (fun i => (hs i.property).1)
    · exact fun a b hb => mem_sInter.mpr fun _ h =>
        (hs h).2.2 _ _ (mem_sInter.mp hb _ h)
  obtain ⟨L,hL⟩ := hmin
  obtain ⟨he,hn,hl⟩ := hL.prop
  obtain ⟨e,heL,hee⟩ := exists_idempotent_in_compact_subsemigroup hc L hn
    he.isCompact fun a _ b hb => hl a b hb
  refine ⟨e,hee,fun a => ?_⟩
  have eq : range (fun b => b * (a * e)) = L := by
    apply hL.eq_of_subset
    · refine ⟨(isCompact_range (hc (a*e))).isClosed,range_nonempty _,?_⟩
      rintro c _ ⟨b,rfl⟩
      exact ⟨c*b,mul_assoc _ _ _⟩
    · rintro _ ⟨b,rfl⟩
      exact hl b _ (hl a _ heL)
  exact (show e ∈ range (fun b => b * (a * e)) by rw [eq]; exact heL)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem fixed_of_norm (P : H →ₗ[ℝ] H) (hc : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hi : ∀ x, P (P x) = P x) (x : H) (hx : ‖x‖ ≤ ‖P x‖) : P x = x := by
  have hb := hc (P x + x)
  rw [map_add,hi,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖P x‖) hb 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [parallelogram_law_with_norm ℝ (P x) x, norm_nonneg (P x - x)]

/-- The range of one idempotent is exactly the intersection of the ranges of all
idempotents in the compact semigroup of contractions. -/
theorem minimum_projection [CompactSpace M] [Nonempty M]
    (hc : ∀ a : M, Continuous (· * a)) (K : M → H →ₗ[ℝ] H)
    (hm : ∀ a b x, K (a*b) x = K a (K b x)) (hn : ∀ a x, ‖K a x‖ ≤ ‖x‖) :
    ∃ e : M, e*e = e ∧ ∀ x, K e x = x ↔ ∀ a : M, a*a = a → K a x = x := by
  obtain ⟨e,he,h⟩ := minimal_left hc
  refine ⟨e,he,fun x => ⟨?_,fun hx => hx e he⟩⟩
  intro hx a ha
  obtain ⟨b,hb⟩ := h a
  apply fixed_of_norm (K a) (hn a) (fun y => by rw [← hm, ha])
  calc
    ‖x‖ = ‖K b (K a x)‖ := by
      conv_lhs => rw [← hx, ← hb, hm, hm]
      rw [hx]
    _ ≤ _ := hn b _

omit [TopologicalSpace M] [T2Space M] in
/-- An exterior symmetry which permutes the family of idempotents preserves
the common range. -/
theorem external_invariance (K : M → H →ₗ[ℝ] H) (e : M)
    (he : ∀ x, K e x = x ↔ ∀ a : M, a*a = a → K a x = x)
    (U : H → H) (hu : ∀ a : M, a*a = a → ∃ b : M, b*b = b ∧
      ∀ x, K a (U x) = U (K b x)) (x : H) (hx : K e x = x) : K e (U x) = U x := by
  apply (he _).mpr
  intro a ha
  obtain ⟨b,hb,h⟩ := hu a ha
  rw [h,(he x).mp hx b hb]

end Szemeredi.Stationary
