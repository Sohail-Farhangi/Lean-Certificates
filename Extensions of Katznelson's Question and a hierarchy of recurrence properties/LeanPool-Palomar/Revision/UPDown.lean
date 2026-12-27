module
public import Revision.UPTags

/-! The derivative family at an arbitrary finite list of earlier sums has smaller weight. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace PET
variable {A : Register}

def derived (F : Set A.Row) (D : Set ℤ) (b : A.Row) : Set A.Row :=
  {z | ∃ r ∈ F, r ≠ 0 ∧ ∃ d ∈ D, z = A.move d r - b}

theorem df_finite {F : Set A.Row} {D : Set ℤ} (hf : F.Finite) (hd : D.Finite)
    (b : A.Row) : (derived F D b).Finite := by
  apply ((hf.prod hd).image (fun x => A.move x.2 x.1 - b)).subset
  rintro _ ⟨r,hr,_,d,hd',rfl⟩
  exact ⟨(r,d),⟨hr,hd'⟩,rfl⟩

theorem down {v : Tag A} {N : Multiset (Tag A)} {F : Set A.Row}
    (hm : Valid (v ::ₘ N)) (hmin : ∀ u ∈ N, v.1 ≤ u.1)
    (h : Covered (v ::ₘ N) F) (hf : F.Finite)
    {D : Set ℤ} (hd : D.Finite) :
    ∃ M : Multiset (Tag A), Valid M ∧ Covered M (derived F D v.2) ∧
      Multiset.IsDershowitzMannaLT (degrees M) (degrees (v ::ₘ N)) := by
  let W := derived F D v.2 ∩ {r | A.Below v.1 r}
  obtain ⟨P,hp,hc,hlt⟩ := flex (F:=W) ((df_finite hf hd v.2).inter_of_left _)
    v.1 (fun r hr => hr.2)
  have hv := hm v (Multiset.mem_cons_self ..)
  refine ⟨reduceBy v N + P,?_,?_,lt_step v N P hlt⟩
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
      exact minus (hm u (Multiset.mem_cons_of_mem hu)) (weaker hv (Nat.succ_le_succ (hmin u hu)))
    exact hp x hx
  intro r hr
  obtain ⟨a,ha,hne,d,hd',he⟩ := hr
  obtain ⟨u,hu,hu'⟩ := (h _ ha).resolve_left hne
  rcases Multiset.mem_cons.mp hu with rfl|hu
  · rcases hc r ⟨⟨a,ha,hne,d,hd',he⟩,he.symm ▸ drift hu' d⟩ with h0|⟨w,hw,hw'⟩
    · exact Or.inl h0
    exact Or.inr ⟨w,Multiset.mem_add.mpr (Or.inr hw),hw'⟩
  subst r
  exact Or.inr ⟨_,Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨u,hu,rfl⟩)),
    drift_sub hu' hv (hmin u hu) d⟩

end PET

end RegisterAction

end Katznelson.Lifting
end
