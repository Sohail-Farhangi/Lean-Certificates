module
public import Revision.AComplex

/-! Separated times in the shrinking windows, with all nonzero differences beyond any prescribed bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
def Advancing (V : Times) := ∀ i, ∀ M : ℤ, ∃ t ∈ V i, M < t

theorem moving {V : Times} (h : Windows V) (r : ℕ) (M : ℤ) :
    ∃ t ∈ V r, M < t := by
  let k := M.toNat + 2
  let : NeZero k := ⟨by unfold k; omega⟩
  let : TopologicalSpace (Multiplicative (ZMod k)) := ⊥
  let : DiscreteTopology (Multiplicative (ZMod k)) := ⟨rfl⟩
  let : MetricSpace (Multiplicative (ZMod k)) := metrizableSpaceMetric _
  obtain ⟨n,hn,ht⟩ := h.hits (Multiplicative.ofAdd (1 : ZMod k))
  have hd := (ht.eventually (show ∀ᶠ a in 𝓝 (1 : Multiplicative (ZMod k)), a = 1 from by simp [nhds_discrete])).and (eventually_ge_atTop r)
  obtain ⟨i,h1,hi⟩ := hd.exists
  have hh : ((n i+1 : ℕ) : ZMod k) = 0 := by
    simpa using congrArg Multiplicative.toAdd h1
  have hu := Nat.le_of_dvd (by omega : 0 < n i+1) ((ZMod.natCast_eq_zero_iff ..).mp hh)
  exact ⟨_,h.anti hi (hn i),by unfold k at hu; omega⟩

theorem separated {V : Times} (hv : Advancing V) (M : ℤ) (ht : 0 ≤ M) :
    ∃ n : ℕ → ℤ, (∀ i, n i ∈ V i) ∧ ∀ i j, i < j → M < n j - n i := by
  choose t ht' he using hv
  let n : ℕ → ℤ := Nat.rec (t 0 0) fun i a => t (i+1) (M+a)
  have hs (i : ℕ) : M + n i < n (i+1) := he _ _
  have hm : StrictMono n := strictMono_nat_of_lt_succ (fun i => by linarith [hs i])
  refine ⟨n,fun i => ?_,fun i j hij => ?_⟩
  · cases i <;> exact ht' _ _
  linarith [hs i,hm.monotone (Nat.succ_le_of_lt hij)]

end Katznelson.Lifting.Averaging
end
