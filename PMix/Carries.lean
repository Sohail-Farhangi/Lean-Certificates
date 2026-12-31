module

public import PMix.RatioCriterion

/-! # Retaining matrix witnesses in a finite dictionary -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Classical
namespace PMix.Wedge

variable {k : ℕ} {ι η : Type*} {A : ι → Square k} {B : Square k}
    {F G : Finset ι} {D : η → Square k}

def Carries (A : ι → Square k) (F : Finset ι) (D : η → Square k) : Prop :=
  ∀ i ∈ F, ∃ j, D j = A i

theorem Carries.mono (h : Carries A F D) (hs : G ⊆ F) : Carries A G D :=
  fun i hi ↦ h i (hs hi)

theorem Carries.word (h : Carries A F D) {l : List ι} (hl : ∀ i ∈ l, i ∈ F) :
    ∃ v, multiply D v = multiply A l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨j,hj⟩ := h i (hl _ List.mem_cons_self)
    obtain ⟨v,hv⟩ := ih fun a ha ↦ hl _ (List.mem_cons_of_mem i ha)
    refine ⟨j::v,?_⟩
    change D j * multiply D v = A i * multiply A l
    rw [hj,hv]

theorem Ratios.finite (h : Ratios A B) :
    ∃ F : Finset ι, ∀ {η : Type} {D : η → Square k}, Carries A F D → Ratios D B := by
  choose a l v ha he using h
  let F := univ.biUnion fun i ↦ (l i ++ v i).toFinset
  refine ⟨F,?_⟩
  intro η D hh i
  have hm (b) (hb : b ∈ l i ++ v i) : b ∈ F :=
    mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr hb⟩
  obtain ⟨p,hp⟩ := hh.word (l := l i) fun b hb ↦ hm b (List.mem_append_left _ hb)
  obtain ⟨q,hq⟩ := hh.word (l := v i) fun b hb ↦ hm b (List.mem_append_right _ hb)
  refine ⟨a i,p,q,ha i,?_⟩
  rw [hp,hq,he]

end PMix.Wedge
