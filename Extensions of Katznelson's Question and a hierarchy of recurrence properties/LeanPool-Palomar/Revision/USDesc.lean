module
public import Revision.USNear
public import Mathlib.Order.WellQuasiOrder

/-! Descending chains of closed normal subgroups stabilize. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K]

omit [Group K] in
theorem trap {L : ℕ → Set K} (hc : ∀ i, IsClosed (L i)) (hm : Antitone L)
    {W : Set K} (hw : IsOpen W) (hh : (⋂ n, L n) ⊆ W) :
    ∃ n, L n ⊆ W := by
  have h : Wᶜ ⊆ ⋃ n, (L n)ᶜ := by
    intro x hx
    by_contra hn
    exact hx (hh (Set.mem_iInter.mpr fun n => by
      by_contra hn'; exact hn (Set.mem_iUnion.mpr ⟨n,hn'⟩)))
  obtain ⟨F,hF⟩ := hw.isClosed_compl.isCompact.elim_finite_subcover _
    (fun n => (hc n).isOpen_compl) h
  refine ⟨F.sup id,fun x hx => ?_⟩
  by_contra hn
  obtain ⟨n,hn',he⟩ := Set.mem_iUnion₂.mp (hF hn)
  exact he (hm (show n ≤ F.sup id from Finset.le_sup (f:=id) hn') hx)

theorem stable (h : NormalNSS K) {L : ℕ → Subgroup K}
    (hc : ∀ i, IsClosed (L i : Set K)) (hn : ∀ i, (L i).Normal) (hm : Antitone L) :
    ∃ n, ∀ m, L n ≤ L m := by
  let N := ⨅ i, L i
  have he : (N : Set K) = ⋂ i, (L i : Set K) := by ext; simp [N]
  have hk : IsClosed (N : Set K) := he.symm ▸ isClosed_iInter hc
  have hN : N.Normal := by
    constructor
    intro x hx y
    exact Subgroup.mem_iInf.mpr fun i => (hn i).conj_mem _ (Subgroup.mem_iInf.mp hx i) _
  obtain ⟨U,hu,he',hl⟩ := h N hk hN
  obtain ⟨n,hn'⟩ := trap hc (fun _ _ hab => hm hab) hu (he ▸ he')
  exact ⟨n,fun m => (hl _ hn').trans (iInf_le L m)⟩


theorem tests {J : Type} [Preorder J] [WellQuasiOrderedLE J]
    (h : NormalNSS K) {N : J → Subgroup K} (hc : ∀ i, IsClosed (N i : Set K))
    (hn : ∀ i, (N i).Normal) (hm : Antitone N) :
    ∃ S : Finset J, ∀ b, ∃ a ∈ S, a ≤ b ∧ N a ≤ N b := by
  classical
  by_contra! no
  choose bad hbad using no
  let C : ℕ → Finset J := Nat.rec ∅ (fun _ s => insert (bad s) s)
  have hC : Monotone C := monotone_nat_of_le_succ (fun n =>
    show C n ⊆ insert (bad (C n)) (C n) from Finset.subset_insert ..)
  obtain ⟨g,hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq (fun i => bad (C i))
  obtain ⟨n,he⟩ := stable h (L:=fun i => N (bad (C (g i)))) (fun _ => hc _)
    (fun _ => hn _) (fun i j hij => hm (hg _ _ hij))
  have hh : bad (C (g n)) ∈ C (g (n+1)) := hC (show g n + 1 ≤ g (n+1) from
    g.strictMono (Nat.lt_succ_self n)) (show bad (C (g n)) ∈ C (g n + 1) from
      Finset.mem_insert_self ..)
  exact hbad _ _ hh (hg n (n+1) (Nat.le_succ n)) (he _)


end Stability

end RegisterAction

end Katznelson.Lifting
end
