module
public import Revision.Plane

/-! A neighborhood of zero with disjoint short translates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


theorem tiny (L : ℕ) (α : Torus) (ha : Injective fun n : ℕ => n • α)
    {U : Set Torus} (hu : IsOpen U) (hs : ∀ i ≤ L, i • α ∈ U) :
    ∃ W : Set Torus, IsOpen W ∧ 0 ∈ W ∧ (∀ x ∈ W, ∀ i ≤ L, x + i • α ∈ U) ∧
    ∀ x y, x ∈ W → y ∈ W → ∀ i ≤ L, ∀ j ≤ L, x + i • α = y + j • α → i = j := by
  let F := {p : ℕ × ℕ | p.1 ≤ L ∧ p.2 ≤ L ∧ p.1 ≠ p.2}
  have hf : F.Finite := ((Set.finite_Iic L).prod (Set.finite_Iic L)).subset
    (fun p h => ⟨h.1,h.2.1⟩)
  let B := (fun p : ℕ × ℕ => p.1 • α - p.2 • α) '' F
  have hb : IsClosed B := (hf.image _).isClosed
  have hn : (0:Torus) ∉ B := by
    rintro ⟨p,hp,h⟩
    exact hp.2.2 (ha (sub_eq_zero.mp h))
  have hc : Continuous fun p : Torus × Torus => p.2 - p.1 :=
    continuous_snd.sub continuous_fst
  obtain ⟨A,D,hA,hD,h⟩ := isOpen_prod_iff.mp (hb.isOpen_compl.preimage hc)
    (0:Torus) (0:Torus) (by simpa)
  let V := ⋂ i ∈ Finset.range (L+1), (· + i • α) ⁻¹' U
  have hv : IsOpen V := isOpen_biInter_finset fun i _ =>
    hu.preimage (continuous_id.add continuous_const)
  have hv' : (0:Torus) ∈ V := Set.mem_iInter₂.mpr fun i hi => by
    simpa only [Set.mem_preimage,zero_add] using hs i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  refine ⟨A ∩ D ∩ V,(hA.inter hD).inter hv,⟨⟨h.1,h.2.1⟩,hv'⟩,
    fun x hx i hi => Set.mem_iInter₂.mp hx.2 i (Finset.mem_range.mpr (by omega)),?_⟩
  intro x y hx hy i hi j hj he
  by_contra hj'
  exact h.2.2 (show (x,y) ∈ A ×ˢ D from ⟨hx.1.1,hy.1.2⟩)
    ⟨(i,j),⟨hi,hj,hj'⟩,by change i • α - j • α = y - x; exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using he)⟩

end Katznelson.Square
end
