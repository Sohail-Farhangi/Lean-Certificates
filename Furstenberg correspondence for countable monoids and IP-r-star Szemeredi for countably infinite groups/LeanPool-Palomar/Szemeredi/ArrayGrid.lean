module
public import Szemeredi.ArrayPerm

/-!
# Subgrid fields of separately exchangeable binary arrays

The field formed by allowing one distinguished index in each part and
a countable auxiliary reservoir is relatively independent of every
noncontaining field over its strict parents.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {d : ℕ} {B : Set ℕ} {x : Cell d} {Ω : Type*} {A : Bits d Ω}

private theorem move_addresses (hB : B.Infinite)
    {c D : Set (Addr d)} (hC : c ⊆ allowed B x) (hc : c.Finite)
    (hD : D ⊆ missesIndex x) (hd : D.Finite) :
    ∃ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) ∧
      (∀ a ∈ c, rename σ a = a) ∧ MapsTo (rename σ) D (allowed B x ∩ missesIndex x) := by
  let K := fun i => insert (x i) ((fun a : Addr d => a.1 i) '' c)
  have hk : ∀ i, K i ⊆ insert (x i) B := by
    intro i t ht
    rcases mem_insert_iff.mp ht with h | ⟨a,ha,rfl⟩
    · exact Or.inl h
    · exact hC ha i
  choose σ hσ hf hg using fun i =>
    move_finite (hB.mono (subset_insert (x i) B)) ((hc.image _).insert _) (hk i)
      (hd.image (fun a : Addr d => a.1 i))
  refine ⟨σ,hσ,?_,?_⟩
  · intro a ha
    refine Prod.ext (funext fun i => ?_) rfl
    exact hf i _ (Or.inr (mem_image_of_mem _ ha))
  · intro a ha
    refine ⟨fun i => hg i (mem_image_of_mem _ ha), ?_⟩
    obtain ⟨i,hi⟩ := hD ha
    exact ⟨i, fun hh => hi ((σ i).injective (hh.trans (hf i (x i) (Or.inl rfl)).symm))⟩

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

theorem grid_movable (hB : B.Infinite) (he : Exchangeable μ A) (x : Cell d) :
    Movable μ (A '' allowed B x) (A '' missesIndex x) (parent A B x) := by
  intro C hC hc D hD hd
  obtain ⟨c,hc',hcf,rfl⟩ := (exists_subset_image_finite_and (f := A)
    (s := allowed B x) (p := fun t => t = C)).mp ⟨C,hC,hc,rfl⟩
  obtain ⟨u,hu,huf,rfl⟩ := (exists_subset_image_finite_and (f := A)
    (s := missesIndex x) (p := fun t => t = D)).mp ⟨D,hD,hd,rfl⟩
  obtain ⟨σ,hs,hf,hg⟩ := move_addresses hB hc' hcf hu huf
  obtain ⟨T,hT,ht⟩ := he σ hs
  refine ⟨T,hT,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    rw [ht, hf a ha]
  · rintro _ ⟨a,ha,rfl⟩
    rw [ht]
    exact bit_meas A (hg ha)

theorem subgrid_fields [IsProbabilityMeasure μ] (hB : B.Infinite)
    (hA : ∀ a, MeasurableSet (A a)) (he : Exchangeable μ A) (x : Cell d) :
    RelativeTo μ (node A B x) (outside A x) (parent A B x) :=
  reservoir (field_le hA _) (field_le hA _) (field_mono A inter_subset_left)
    (field_mono A inter_subset_right) ((to_countable (allowed B x)).image A)
    rfl rfl (grid_movable hB he x)

omit m₀ in
theorem comap_field {T : Ω → Ω} {S U : Set (Addr d)} {σ : Fin d → Equiv.Perm ℕ}
    (hT : ∀ a, T ⁻¹' A a = A (rename σ a)) (h : rename σ '' S = U) :
    (field A S).comap T = field A U := by
  rw [field, comap_generateFrom, field, ← h]
  apply congrArg generateFrom
  ext D
  constructor
  · rintro ⟨_, ⟨a,ha,rfl⟩, rfl⟩
    exact ⟨rename σ a, mem_image_of_mem _ ha, (hT a).symm⟩
  · rintro ⟨_, ⟨a,ha,rfl⟩, rfl⟩
    exact ⟨A a, mem_image_of_mem _ ha, hT a⟩

omit m₀ in
theorem swap_allowed {y : Cell d} (hx : ∀ i, x i ∉ B) (hy : ∀ i, y i ∉ B) :
    rename (fun i => Equiv.swap (x i) (y i)) '' allowed B x = allowed B y := by
  have ha : ∀ u v : Cell d, (∀ i, u i ∉ B) → (∀ i, v i ∉ B) →
      MapsTo (rename (fun i => Equiv.swap (u i) (v i))) (allowed B u) (allowed B v) := by
    intro u v hu hv a h i
    change Equiv.swap (u i) (v i) (a.1 i) ∈ insert (v i) B
    rcases mem_insert_iff.mp (h i) with h' | h'
    · rw [h', Equiv.swap_apply_left]; exact mem_insert _ _
    · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem h' (hu i))
        (ne_of_mem_of_not_mem h' (hv i))]
      exact Or.inr h'
  refine subset_antisymm (ha _ _ hx hy).image_subset ?_
  intro a h
  refine ⟨_, ha _ _ hy hx h, Prod.ext (funext fun i => ?_) rfl⟩
  change Equiv.swap (x i) (y i) (Equiv.swap (y i) (x i) (a.1 i)) = a.1 i
  rw [Equiv.swap_comm (y i), Equiv.swap_apply_self]

omit m₀ in
theorem swap_parent {y : Cell d} (hx : ∀ i, x i ∉ B) (hy : ∀ i, y i ∉ B) :
    rename (fun i => Equiv.swap (x i) (y i)) '' (allowed B x ∩ missesIndex x) =
      allowed B y ∩ missesIndex y := by
  let σ := fun i => Equiv.swap (x i) (y i)
  have hm : ∀ a, rename σ a ∈ missesIndex y ↔ a ∈ missesIndex x := by
    intro a
    apply exists_congr
    intro i
    change σ i (a.1 i) ≠ y i ↔ a.1 i ≠ x i
    rw [← show σ i (x i) = y i from Equiv.swap_apply_left _ _, (σ i).injective.ne_iff]
  rw [← swap_allowed hx hy]
  ext a
  constructor
  · rintro ⟨b,⟨hb,h⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hb, (hm b).mpr h⟩
  · rintro ⟨⟨b,hb,rfl⟩,h⟩
    exact ⟨b,⟨hb,(hm b).mp h⟩,rfl⟩

end Szemeredi.Seeds.Array
