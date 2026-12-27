module
public import Szemeredi.ArrayExpand

/-! # Outside fields for nodes with arbitrary finite support -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {d : ℕ} {B : Set ℕ} {x y : Cell d} {Ω : Type*} {A : Bits d Ω}
  {I J : Finset (Fin d)}

def misses (x : Cell d) (I : Finset (Fin d)) : Set (Addr d) :=
  {a | ∃ i ∈ I, a.1 i ≠ x i}

theorem scope_outside (hx : ∀ i, x i ∉ B) (hm : ∃ i ∈ I, i ∉ J ∨ y i ≠ x i) :
    scope A B y J ≤ field A (misses x I) := by
  apply field_mono
  intro a ha
  obtain ⟨i,hi,hm⟩ := hm
  refine ⟨i,hi,?_⟩
  rcases ha i with h|h
  · exact ne_of_mem_of_not_mem h (hx _)
  · exact fun hh => hm.elim (fun h' => h' h.1) (fun h' => h' (h.2.symm.trans hh))

theorem strict_outside (hx : ∀ i, x i ∉ B) : strict A B x I ≤ field A (misses x I) :=
  iSup_le fun i => scope_outside hx ⟨i.val,i.prop,Or.inl (Finset.notMem_erase _ _)⟩

theorem bit_strict {a : Addr d} (ha : a ∈ block B x I) (hm : a ∈ misses x I) :
    MeasurableSet[strict A B x I] (A a) := by
  obtain ⟨i,hi,hne⟩ := hm
  apply (le_iSup (fun r : I => scope A B x (I.erase r.val)) ⟨i,hi⟩)
  apply bit_meas
  intro r
  exact (ha r).imp_right fun p =>
    ⟨Finset.mem_erase.mpr ⟨fun he => hne ((show r = i from he) ▸ p.2), p.1⟩,p.2⟩

private theorem move_block (hB : B.Infinite)
    {c D : Set (Addr d)} (hC : c ⊆ block B x I) (hc : c.Finite)
    (hD : D ⊆ misses x I) (hd : D.Finite) :
    ∃ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) ∧
      (∀ a ∈ c, rename σ a = a) ∧ MapsTo (rename σ) D (block B x I ∩ misses x I) := by
  let V := fun i => {v | v ∈ B ∨ (i ∈ I ∧ v = x i)}
  let K := fun i => {v | i ∈ I ∧ v = x i} ∪ ((fun a : Addr d => a.1 i) '' c)
  have hv : ∀ i, (V i).Infinite := fun _ => hB.mono fun _ h => Or.inl h
  have hf : ∀ i, (K i).Finite := fun i =>
    ((finite_singleton (x i)).subset (show {v | i ∈ I ∧ v = x i} ⊆ {x i} from fun _ h => h.2)).union (hc.image _)
  have hk : ∀ i, K i ⊆ V i := by
    rintro i v (h|⟨a,ha,rfl⟩)
    · exact Or.inr h
    · exact hC ha i
  choose σ hσ hfix hg using fun i =>
    move_finite (hv i) (hf i) (hk i) (hd.image (fun a : Addr d => a.1 i))
  refine ⟨σ,hσ,?_,?_⟩
  · intro a ha
    refine Prod.ext (funext fun i => ?_) rfl
    exact hfix i _ (Or.inr (mem_image_of_mem _ ha))
  · intro a ha
    refine ⟨fun i => hg i (mem_image_of_mem _ ha), ?_⟩
    obtain ⟨i,hi,hne⟩ := hD ha
    exact ⟨i,hi,fun hh => hne ((σ i).injective (hh.trans
      (hfix i (x i) (Or.inl ⟨hi,rfl⟩)).symm))⟩

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

theorem scope_movable (hB : B.Infinite) (he : Exchangeable μ A) (x : Cell d)
    (I : Finset (Fin d)) :
    Movable μ (A '' block B x I) (A '' misses x I) (strict A B x I) := by
  intro C hC hc D hD hd
  obtain ⟨c,hc',hcf,rfl⟩ := (exists_subset_image_finite_and (f := A)
    (s := block B x I) (p := fun t => t = C)).mp ⟨C,hC,hc,rfl⟩
  obtain ⟨u,hu,huf,rfl⟩ := (exists_subset_image_finite_and (f := A)
    (s := misses x I) (p := fun t => t = D)).mp ⟨D,hD,hd,rfl⟩
  obtain ⟨σ,hs,hf,hg⟩ := move_block hB hc' hcf hu huf
  obtain ⟨T,hT,ht⟩ := he σ hs
  refine ⟨T,hT,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    rw [ht, hf a ha]
  · rintro _ ⟨a,ha,rfl⟩
    rw [ht]
    exact bit_strict (hg ha).1 (hg ha).2

theorem subgrid_scope [IsProbabilityMeasure μ] (hB : B.Infinite) (hx : ∀ i, x i ∉ B)
    (hA : ∀ a, MeasurableSet (A a)) (he : Exchangeable μ A) (I : Finset (Fin d)) :
    RelativeTo μ (scope A B x I) (field A (misses x I)) (strict A B x I) :=
  reservoir (field_le hA _) (field_le hA _) (strict_le _ _ _ _)
    (strict_outside hx) ((to_countable (block B x I)).image A)
    rfl rfl (scope_movable hB he x I)

end Szemeredi.Seeds.Array
