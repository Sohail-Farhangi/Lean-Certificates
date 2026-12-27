module
public import Szemeredi.ArrayLabels

/-! # Restricting an array to a subset of the distinguished directions -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {d k : ℕ} {B : Set ℕ} {x : Cell d} {Ω : Type*} {A F : Bits d Ω}
  {I J : Finset (Fin d)}

/-- The subgrid using a distinguished index only in directions belonging to I. -/
def block (B : Set ℕ) (x : Cell d) (I : Finset (Fin d)) : Set (Addr d) :=
  {a | ∀ i, a.1 i ∈ B ∨ (i ∈ I ∧ a.1 i = x i)}

abbrev scope (A : Bits d Ω) (B : Set ℕ) (x : Cell d) (I : Finset (Fin d)) :=
  field A (block B x I)

abbrev strict (A : Bits d Ω) (B : Set ℕ) (x : Cell d) (I : Finset (Fin d)) :=
  ⨆ i : I, scope A B x (I.erase i.val)

theorem block_mono (h : I ⊆ J) : block B x I ⊆ block B x J :=
  fun _ ha i => (ha i).imp_right fun hi => ⟨h hi.1,hi.2⟩

theorem scope_mono (h : I ⊆ J) : scope A B x I ≤ scope A B x J :=
  field_mono _ (block_mono h)

theorem strict_le (A : Bits d Ω) (B : Set ℕ) (x : Cell d) (I : Finset (Fin d)) :
    strict A B x I ≤ scope A B x I :=
  iSup_le fun _ => scope_mono (Finset.erase_subset _ _)

/-- Inactive coordinates use B and are folded into the countable bit index. -/
abbrev Pad (d : ℕ) (B : Set ℕ) := (Fin d → B) × ℕ

variable (e : I ≃ Fin k) (π : ℕ → Pad d B)

def expand (a : Addr k) : Addr d :=
  (fun i => if hi : i ∈ I then a.1 (e ⟨i,hi⟩) else ((π a.2).1 i).val, (π a.2).2)

def takeCell (x : Cell d) : Cell k := fun j => x (e.symm j).val

theorem expand_on (a : Addr k) (i : Fin d) (hi : i ∈ I) :
    (expand e π a).1 i = a.1 (e ⟨i,hi⟩) :=
  dite_eq_left hi

theorem expand_off (a : Addr k) (i : Fin d) (hi : i ∉ I) :
    (expand e π a).1 i ∈ B := by
  simp only [expand, dite_eq_right hi]
  exact ((π a.2).1 i).prop

theorem takeCell_on (i : Fin d) (hi : i ∈ I) :
    takeCell e x (e ⟨i,hi⟩) = x i := by simp [takeCell]

theorem expand_surj (hπ : Function.Surjective π)
    {a : Addr d} (ha : ∀ i ∉ I, a.1 i ∈ B) :
    ∃ b : Addr k, b.1 = takeCell e a.1 ∧ expand e π b = a := by
  let pad : Fin d → B := fun i =>
    if hi : i ∈ I then (π 0).1 i else ⟨a.1 i,ha i hi⟩
  obtain ⟨s,hs⟩ := hπ (pad,a.2)
  refine ⟨(takeCell e a.1,s),rfl,Prod.ext (funext fun i => ?_) ?_⟩
  · by_cases hi : i ∈ I
    · rw [expand_on e π _ i hi]
      exact takeCell_on e i hi
    simp [expand, hi, hs, pad]
  · simp [expand, hs]

theorem expand_allowed (hπ : Function.Surjective π) :
    expand e π '' allowed B (takeCell e x) = block B x I := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩ i
    by_cases hi : i ∈ I
    · rw [expand_on e π _ _ hi]
      have h := mem_insert_iff.mp (hb (e ⟨i,hi⟩))
      rw [takeCell_on e _ hi] at h
      exact h.elim (fun q => Or.inr ⟨hi,q⟩) Or.inl
    exact Or.inl (expand_off e π b i hi)
  · intro ha
    obtain ⟨b,hb,he⟩ := expand_surj e π hπ (a := a) fun i hi =>
      (ha i).resolve_right fun q => hi q.1
    refine ⟨b, fun j => ?_,he⟩
    rw [hb]
    exact (ha (e.symm j).val).elim (fun h => Or.inr h) (fun h => Or.inl h.2)

def extendPerm (σ : Fin k → Equiv.Perm ℕ) (i : Fin d) : Equiv.Perm ℕ :=
  if hi : i ∈ I then σ (e ⟨i,hi⟩) else Equiv.refl _

theorem expand_rename (σ : Fin k → Equiv.Perm ℕ) (a : Addr k) :
    rename (extendPerm e σ) (expand e π a) = expand e π (rename σ a) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i ∈ I <;> simp [expand,rename,extendPerm,hi]

theorem Joint.expand [MeasurableSpace Ω] {μ : Measure Ω} (h : Joint μ A F) :
    Joint μ (A ∘ Array.expand e π) (F ∘ Array.expand e π) := by
  intro σ hs
  have he : ∀ i, finiteSupport (extendPerm e σ i) := by
    intro i
    by_cases hi : i ∈ I
    · rw [extendPerm, dite_eq_left hi]
      exact hs _
    simp [extendPerm,hi,finiteSupport]
  obtain ⟨T,hT,ha,hf⟩ := h _ he
  exact ⟨T,hT,fun a => (ha _).trans (congrArg A (expand_rename e π σ a)),
    fun a => (hf _).trans (congrArg F (expand_rename e π σ a))⟩

theorem expand_node (hπ : Function.Surjective π) :
    node (A ∘ expand e π) B (takeCell e x) = scope A B x I := by
  rw [node, field, image_comp, expand_allowed e π hπ]

end Szemeredi.Seeds.Array
