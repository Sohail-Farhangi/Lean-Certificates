module
public import Revision.GPhase

/-! From the special-polynomial test basis to simultaneous centered phase tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


variable {S : Set ℕ}

theorem nil_many (h : NilBohrRecurrent S) (K : Finset SpecialGP) {δ : ℝ} (hd : 0 < δ) :
    ∃ d : ℕ, 0 < d ∧ d ∈ S ∧ ∀ P ∈ K, integerDistance (P.eval d) < δ := by
  let e := K.equivFin
  let P : Fin K.card → SpecialGP := fun i => (e.symm i).val
  obtain ⟨d,hp,hd',hh⟩ := h (K.card+1) (by omega)
    (Fin.cons (.atom 0 1 one_pos) P) δ hd
  refine ⟨d,hp,hd',fun p hp => ?_⟩
  simpa [P] using hh (e ⟨p,hp⟩).succ

theorem provides (h : NilBohrRecurrent S) :
    ∃ L : Filter ℕ, L.NeBot ∧ Zeros L ∧ ∀ᶠ n in L, 0 < n ∧ n ∈ S := by
  classical
  let I := Finset SpecialGP × ℕ
  let ε := fun l : ℕ => 1 / ((l:ℝ)+1)
  choose d hd hs hg using fun i : I => nil_many h i.1 (show 0 < ε i.2 by unfold ε; positivity)
  refine ⟨Filter.map d atTop,inferInstance,fun P => ?_,
    eventually_map.mpr (Eventually.of_forall fun i => ⟨hd i,hs i⟩)⟩
  rw [Close,Metric.tendsto_nhds]
  intro a ha
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt ha
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop (({P},l):I)] with i hi
  have he : ε i.2 ≤ ε l := one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (by exact_mod_cast hi.2 : (l:ℝ) ≤ i.2) _)
  rw [Real.dist_eq,sub_zero]
  exact (hg i P (hi.1 (mem_singleton_self _))).trans_le (he.trans hl.le)

theorem realizes (h : NilBohrRecurrent S) {P : ℤ → Prop} (hp : Near P) :
    ∃ d : ℕ, 0 < d ∧ d ∈ S ∧ P d := by
  obtain ⟨L,hb,hz,hs⟩ := provides h
  obtain ⟨d,⟨h₁,h₂⟩,h₃⟩ := (hs.and (phase hz hp)).exists
  exact ⟨d,h₁,h₂,h₃⟩

end Katznelson.Expressions
end
