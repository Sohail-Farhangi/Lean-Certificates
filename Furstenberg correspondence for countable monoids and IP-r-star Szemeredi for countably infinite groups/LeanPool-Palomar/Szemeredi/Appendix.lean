module

public import Szemeredi.AppendixRemoval
public import Szemeredi.AppendixOne
public import Szemeredi.AppendixDynamical
public import Szemeredi.GraphReduction

/-!
# Appendix A. A lower bound from simplex removal

The removal theorem is unconditional.  The dynamical inequality takes
the same independent-seed representation as the recurrence argument.
The two lemmas at the end specialize it to the row insertion hypothesis
and to the unconditional one-axis case.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Szemeredi.Simplex
universe u v
attribute [local instance] Ultrafilter.mul

variable {k : ℕ} {δ : ℝ}

theorem lines_nonempty (k : ℕ) (v : ℝ) : (lines k v).Nonempty :=
  ⟨0,0,le_rfl,0,fun H => by simpa using t_nonneg H,by simp⟩

/-- The line definition is exactly the supremum of infima in the paper. -/
theorem envelope_formula (hδ : δ ≤ 1) :
    envelope k δ = sSup {z | ∃ a : ℝ, 0 ≤ a ∧
      a * δ + sInf (range (fun H : Graph k => t H - a * d H)) = z} := by
  let F (a : ℝ) := range (fun H : Graph k => t H - a * d H)
  let T := {z | ∃ a : ℝ, 0 ≤ a ∧ a * δ + sInf (F a) = z}
  have hn (a) : (F a).Nonempty := ⟨_,unitGraph k,rfl⟩
  have hs : T ⊆ lines k δ := by
    rintro _ ⟨a,ha,rfl⟩
    have h : BddBelow (F a) := by
      refine ⟨-a,?_⟩
      rintro _ ⟨H,rfl⟩
      linarith [t_nonneg H,mul_le_mul_of_nonneg_left (d_le H) ha]
    refine ⟨a,ha,sInf (F a),fun H => ?_,rfl⟩
    rw [add_comm]
    exact le_sub_iff_add_le.mp (csInf_le h ⟨H,rfl⟩)
  refine le_antisymm (csSup_le (lines_nonempty _ _) ?_)
    (csSup_le_csSup (bounded hδ) ⟨_,0,le_rfl,rfl⟩ hs)
  rintro _ ⟨a,ha,b,h,rfl⟩
  refine le_trans ?_ (le_csSup ((bounded hδ).mono hs) (show a * δ + sInf (F a) ∈ T from ⟨a,ha,rfl⟩))
  · apply add_le_add_right
    apply le_csInf (hn a)
    rintro _ ⟨H,rfl⟩
    exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (h H))

/-- The full chain of inequalities in Proposition A.1. -/
theorem Comparison.proposition (h : Comparison k) (hδ : 0 < δ)
    {G : Type u} [Group G] {X : Type v} [MeasurableSpace X] (P : PSystem k G X)
    {A : Set X} (ha : MeasurableSet A) (hm : δ ≤ P.μ.real A)
    (p : Ultrafilter G) (hp : p*p = p) :
    ∃ c : ℝ, Tendsto (P.corr A) p (𝓝 c) ∧ envelope k δ ≤ c ∧
      δ / (2-δ) * removal k (δ/2) ≤ envelope k δ ∧ 0 < δ / (2-δ) * removal k (δ/2) := by
  have hδ' := hm.trans measureReal_le_one
  obtain ⟨c,hc,ht⟩ := h.limit hδ P ha hm p hp
  exact ⟨c,ht,hc,basic_bound hδ hδ',removal_bound_pos hδ hδ'⟩

theorem comparison_of_insertion (h : Szemeredi.Graph.Suffix.ExtendRows k) : Comparison k :=
  comparison_of_realizable h.realizable

theorem comparison_one : Comparison 1 := by
  intro μ hi p hp v hv hm
  obtain ⟨c,hc,ht⟩ := (symbolicSystem hi).idempotent_bound
    (isClopen_mainEvent 1).isClosed.measurableSet p hp
  have he : (symbolicSystem hi).corr (mainEvent 1) =
      fun g => (μ : Measure _).real (cornerEvent 1 g) := by
    funext g
    rw [PSystem.corr,symbolic_corner]
    rfl
  rw [he] at ht
  rw [envelope_one hv.le (hm.trans measureReal_le_one),
    ← tendsto_nhds_unique ht (Seeds.tendsto_corner μ p)]
  simpa [pairLower] using (pairLower_mono hm hv.le (k := 1) (by simp [hv.le])).trans hc

end Szemeredi.Simplex
