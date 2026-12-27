module
public import Revision.XELines

/-! Freeze a designated coordinate and move the base by any Ellis map up to a central integral translate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X]

variable {I : Type} (T : System X) (u : I → ℤ)
def lever (i : I) : Set (Pack T I) := {q | q ∈ Holds T (lines T u) ∧ q.2 i = 1}

theorem lever_compact (i : I) : IsCompact (lever T u i) :=
  ((closed_holds (T:=T) (C:=lines T u) isClosed_closure).inter
    (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const)).isCompact

omit [CompactSpace X] in
theorem lever_moves (i : I) (n : ℤ) : motion T u (u i*n) (-n) ∈ lever T u i := by
  refine ⟨on_line T u _ _,?_⟩
  change Hull.step T (u i*n + u i*(-n)) = 1
  rw [mul_neg,add_neg_cancel]
  exact ee _ (funext T.zero)

theorem lever_project (i : I) (hi : u i ≠ 0) (p : E T) :
    ∃ q ∈ lever T u i, ∃ b : ℤ, q.1 = Hull.step T b * p := by
  let k : ℤ := |u i|
  have hk : 0 < k := abs_pos.mpr hi
  let B := Finset.Ico 0 k
  let A (b : ℤ) := {x : E T | Hull.step T (-b) * x ∈ Prod.fst '' lever T u i}
  have ha : IsClosed (⋃ b ∈ B, A b) := by
    refine isClosed_biUnion_finset fun b _ => ?_
    exact ((lever_compact T u i).image continuous_fst).isClosed.preimage (Hull.left T (-b))
  have hu : Set.range (Hull.step T) ⊆ ⋃ b ∈ B, A b := by
    rintro _ ⟨m,rfl⟩
    refine Set.mem_iUnion.mpr ⟨m % k,Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr
      ⟨Int.emod_nonneg _ hk.ne',Int.emod_lt_of_pos _ hk⟩,?_⟩⟩
    have hv : u i ∣ -(m % k)+m := by
      have h : u i ∣ k := by simp [k]
      rw [neg_add_eq_sub]
      exact h.trans (by rw [Int.emod_def]; exact ⟨m/k,by ring⟩)
    obtain ⟨n,hn⟩ := hv
    refine ⟨_,lever_moves T u i n,?_⟩
    change Hull.step T (u i*n) = _
    rw [← step_add,hn]
  obtain ⟨b,hb'⟩ := Set.mem_iUnion.mp (closure_minimal hu ha (dense_step T p))
  obtain ⟨_,q,hq,hb⟩ := Set.mem_iUnion.mp hb'
  exact ⟨q,hq,-b,hb⟩


end Katznelson.Progression
end
