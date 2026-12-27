module
public import Revision.TDense
public import Revision.Periodic

/-! Uniform finite windows for both the base and the reservoirs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


theorem window {Y I : Type} [MetricSpace Y] [CompactSpace Y] {Z : I → Type}
    [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)] (p : ∀ i, Y → Z i)
    (hp : ∀ i, Continuous (p i)) (he : ∀ x y, (∀ i, p i x = p i y) → x = y)
    {ε : ℝ} (hε : 0 < ε) : ∃ K : Finset I, ∀ x y, (∀ i ∈ K, p i x = p i y) → dist x y < ε := by
  let C := {a : Y × Y | ε ≤ dist a.1 a.2}
  let U := fun i => {a : Y × Y | p i a.1 ≠ p i a.2}
  have hc : IsCompact C := (isClosed_le continuous_const continuous_dist).isCompact
  have ho (i) : IsOpen (U i) := (isClosed_eq ((hp i).comp continuous_fst)
    ((hp i).comp continuous_snd)).isOpen_compl
  obtain ⟨K,hK⟩ := hc.elim_finite_subcover U ho (by
    intro a ha
    by_contra hh
    have eq := he a.1 a.2 (fun i => by_contra fun h => hh (Set.mem_iUnion.mpr ⟨i,h⟩))
    exact (not_le.mpr (by rw [eq,dist_self]; exact hε)) (show ε ≤ dist a.1 a.2 from ha))
  refine ⟨K,fun x y h => lt_of_not_ge fun hh => ?_⟩
  obtain ⟨i,hi,hne⟩ := Set.mem_iUnion₂.mp (hK (show (x,y) ∈ C from hh))
  exact hne (h i hi)

theorem base_window {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ j, L ≤ drum.T j ∧ ∀ x y, drum.coord j x = drum.coord j y → dist x y < ε := by
  obtain ⟨K,hK⟩ := window drum.coord drum.coord_cont (fun _ _ h => Subtype.ext (funext h)) hε
  refine ⟨max L (K.sup id),le_trans (le_max_left _ _) (drum.grow.id_le _),fun _ _ h =>
    hK _ _ (fun i hi => drum.lower ((Finset.le_sup (f := id) hi).trans (le_max_right _ _)) h)⟩

theorem period {Y : Type} {v : ℤ → Y} {m : ℕ} (hm : 0 < m) (hv : Periodic v m) :
    Periodic v (drum.T m) := by
  have h : m ∣ drum.T m := dvd_mul_of_dvd_right (Nat.dvd_factorial hm (by omega : m ≤ m+1)) 4
  obtain ⟨k,hk⟩ := h
  rw [hk,Nat.cast_mul,mul_comm]
  exact hv.int_mul k

end Katznelson.Stack
end
