module
public import Revision.XQEasy
public import Revision.XQMixed

/-! Relative simultaneous polynomial recurrence over the full continuation factor for all minimal distal systems. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

theorem saturation_pet (hm : T.Minimal) (h : Proper F) : Rich T F 0 := by
  have ha (w : Multiset ℕ) : Available T w := by
    refine Multiset.wellFounded_isDershowitzMannaLT.induction (C:=Available T) w ?_
    intro u ih M e H hh hc
    subst u
    by_cases he : ∀ p ∈ H, p.natDegree ≤ 1
    · exact easy hm hh he
    push Not at he
    obtain ⟨r,hr,hr'⟩ := he
    obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image H natDegree ⟨r,hr⟩
    by_cases hl : 1 < p.natDegree
    · apply focus hm hh hp (e:=0) (Or.inl rfl) (fun q hq ht =>
        ((hl.trans_le (hmin q hq)).not_ge ht).elim)
      intro D
      obtain ⟨N,hn,hv⟩ := reduction hh hc hp hmin D
      exact ih _ hn N rfl _ (chopped _ (hh.1 _ hp)) hv

    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image H natDegree ⟨r,hr⟩
    let N := M.erase (label p)
    have hn : Multiset.IsDershowitzMannaLT (weightOf N) (weightOf M) := by
      have hh' := drop_label (label p) N
      rwa [show label p ::ₘ N = M from Multiset.cons_erase (hc p hp)] at hh'
    refine mixed hm hh hb (hr'.trans_le (hmax r hr)) hmax (M:=N) ?_ (ih _ hn)
    intro q hq
    obtain ⟨hq,hq'⟩ := upper.mp hq
    have he : label q ≠ label p := by
      intro h'
      have hh' : q.natDegree = p.natDegree := congrArg Prod.fst h'
      exact hl (hh' ▸ hq')
    exact (Multiset.mem_erase_of_ne he).mpr (hc q hq)
  exact ha _ _ rfl _ h (badge_list _)


end Katznelson.Progression
end
