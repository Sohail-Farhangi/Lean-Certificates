module

public import PMix.LimitPredecessor

/-! # Every limiting roof is a block image of a strictly positive row -/
@[expose] public section
noncomputable section
namespace PMix.Window
open PMix.Wedge PMix.Tree Matrix Set Filter
open scoped Matrix Topology

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem Regular.previous [Finite ι] (r : Regular D δ h ω) {x : Row k}
    (hx : MapClusterPt x atTop (fun b ↦ unitHeight (height A h ω b))) :
    ∃ i p, (∀ j, 0 < p j) ∧ p ᵥ* A i = x := by
  let E : Set (Row k) := Icc (fun _ ↦ δ / D.B) 1
  let S := ⋃ i, (fun p ↦ p ᵥ* A i) '' E
  have hc : IsCompact S := by
    apply isCompact_iUnion
    intro i
    exact isCompact_Icc.image (by unfold vecMul dotProduct; fun_prop)
  have hs : x ∈ S := by
    refine hc.isClosed.mem_of_mapClusterPt hx ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    refine mem_iUnion.mpr ⟨ω b,_,predecessor_bounds r b,?_⟩
    simp only [Nat.succ_eq_add_one,smul_vecMul,unitHeight,one_height]
  obtain ⟨i,p,hp,hx'⟩ := mem_iUnion.mp hs
  exact ⟨i,p,fun j ↦ (div_pos r.rich.pos (D.stretch i).pos).trans_le (hp.1 j),hx'⟩

end PMix.Window
