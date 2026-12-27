module
public import Revision.XKLoops

/-! Every open set containing an infinite context class already contains the class at a finite stage. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
open Hull Drive
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

theorem power_step (k : ℤ) : (step T 1) ^ k = step T k := by
  let f : Multiplicative ℤ →* E T :=
    ⟨⟨fun n => step T n.toAdd,ee T (funext T.zero)⟩,fun _ _ => step_add T _ _⟩
  have h := map_zpow f (Multiplicative.ofAdd 1) k
  simpa [f] using h.symm

theorem approx (hm : T.Minimal) (x : X) {U : Set X} (hu : IsOpen U)
    (hx : ∀ y, Agree T Set.univ x y → y ∈ U) :
    ∃ k, ∀ y, Agree T (Set.Iic k) x y → y ∈ U := by
  by_contra! hn
  let F := fun k => {y | Agree T (Set.Iic k) x y} ∩ Uᶜ
  have hc (k : ℕ) : IsClosed (F k) :=
    ((closed_agree hm _).preimage (show Continuous (fun y : X => (x,y)) from
      continuous_const.prodMk continuous_id)).inter hu.isClosed_compl
  have ha : Antitone F := by
    intro k l h y hy
    exact ⟨fun I _ u e => hy.1 I u (le_trans (show Fintype.card I ≤ k from e) h),hy.2⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    ha.directed_ge hn (fun i => (hc i).isCompact) hc
  have hh := Set.mem_iInter.mp hy
  exact (hh 0).2 (hx y (fun I _ u _ e => (hh (Fintype.card I)).1 I u Set.self_mem_Iic e))


end Katznelson.RightGroup
end
