module

public import Szemeredi.Annuli

/-! # Local minima on a free group -/
@[expose] public section
noncomputable section
open Set FreeGroup MeasureTheory Filter
open scoped ENNReal
namespace Szemeredi.Tree

variable {G : Type*} [Group G] [Countable G]

/-- An exclusion along a single edge bounds the intensity by one half. -/
theorem edge_bound {B : Set G} {a : G} (h : ∀ x ∈ B, a*x ∉ B) :
    dmp B ≤ 1/2 := by
  classical
  obtain ⟨ν,hi,hm,_⟩ := attaining B
  have hd : Disjoint (hit B) (shift B a ⁻¹' hit B) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    change x.val 1 = true at hx
    change x.val (1*a) = true at hx'
    rw [one_mul] at hx'
    obtain ⟨t,ht⟩ := x.property {1,a} (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hx
      · exact hx')
    exact h t (by simpa using ht 1 (by simp)) (ht a (by simp))
  have hE := (hit_clopen B).isClosed.measurableSet
  have hle : (ν : Measure (hull B)).real (hit B ∪ shift B a ⁻¹' hit B) ≤ 1 :=
    measureReal_le_one
  rw [measureReal_union hd (hE.preimage (hi a).measurable),
      (hi a).measureReal_preimage hE.nullMeasurableSet, hm] at hle
  linarith

def coin : Measure Bool :=
  (2:ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance coin_prob : IsProbabilityMeasure coin := by
  apply isProbabilityMeasure_iff_real.mpr
  norm_num [coin,measureReal_def,Measure.add_apply,Measure.smul_apply,ENNReal.toReal_add]

theorem coin_mass : coin.real {true} = 1/2 := by
  norm_num [coin,measureReal_def,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply]

theorem coin_preserved (π : Equiv.Perm Bool) : MeasurePreserving π coin coin := by
  have hp := measurable_of_finite π
  refine ⟨hp,?_⟩
  unfold coin
  rw [Measure.map_smul _ hp.aemeasurable,Measure.map_add _ _ hp,Measure.map_dirac,Measure.map_dirac]
  have h : π true ≠ π false := π.injective.ne (by decide)
  cases ht : π true <;> cases hf : π false <;> simp [ht,hf,add_comm] at *

/-- The presence of both classes of a parity homomorphism forces density at least one half. -/
theorem parity_lower (χ : G →* Equiv.Perm Bool) {B : Set G}
    (hp : ∀ (b : Bool) (F : Finset G), (∀ x ∈ F, χ x b = true) →
        ∃ t, ∀ x ∈ F, x*t ∈ B) :
    1/2 ≤ dmp B := by
  rw [← coin_mass]
  exact name_bound coin (fun g b => χ g b) (by simp) (by simp [Equiv.Perm.mul_apply])
    (fun g => coin_preserved (χ g)) (measurableSet_singleton true) hp

variable {α : Type*}

local instance wordCountable [Countable α] : Countable (FreeGroup α) :=
  inferInstanceAs (Countable (Quot _))

def minima (u : FreeGroup α → ℝ) : Set (FreeGroup α) :=
  {x | ∀ a : α, u x < u (of a*x) ∧ u x < u ((of a)⁻¹*x)}

def Independent (F : Set (FreeGroup α)) : Prop :=
  ∀ x ∈ F, ∀ a : α, of a*x ∉ F ∧ (of a)⁻¹*x ∉ F

theorem independent (u : FreeGroup α → ℝ) : Independent (minima u) := by
  intro x hx a
  constructor
  · intro hy
    have h := (hy a).2
    rw [inv_mul_cancel_left] at h
    exact (hx a).1.asymm h
  · intro hy
    have h := (hy a).1
    rw [mul_inv_cancel_left] at h
    exact (hx a).2.asymm h

def parity (α : Type*) : FreeGroup α →* Equiv.Perm Bool :=
  lift (fun _ : α => Equiv.swap true false)

theorem parity_independent (b : Bool) {F : Set (FreeGroup α)}
    (hf : ∀ x ∈ F, parity α x b = true) : Independent F := by
  intro x hx a
  have he := hf x hx
  unfold parity at he
  constructor <;> intro hy <;> have h := hf _ hy <;>
    simp [parity, Equiv.Perm.mul_apply, he] at h

/-- A thresholded labeling is universal if it realizes each finite bit pattern. -/
def Universal (u : G → ℝ) : Prop :=
  ∀ (L W : Finset G), Disjoint L W → ∃ t,
    (∀ x ∈ L, u (x*t) < 1/2) ∧ (∀ x ∈ W, 1/2 ≤ u (x*t))

theorem fit [Fintype α] {u : FreeGroup α → ℝ} (hu : Universal u)
    {F : Finset (FreeGroup α)} (hF : Independent (F : Set (FreeGroup α))) :
    ∃ t, ∀ x ∈ F, x*t ∈ minima u := by
  classical
  let P := F ×ˢ (Finset.univ : Finset α)
  let W := (P.image (fun p => of p.2 * p.1)) ∪ (P.image (fun p => (of p.2)⁻¹ * p.1))
  have hd : Disjoint F W := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases Finset.mem_union.mp hz' with h|h
    · obtain ⟨⟨x,a⟩,hp,rfl⟩ := Finset.mem_image.mp h
      exact (hF x (Finset.mem_product.mp hp).1 a).1 hz
    · obtain ⟨⟨x,a⟩,hp,rfl⟩ := Finset.mem_image.mp h
      exact (hF x (Finset.mem_product.mp hp).1 a).2 hz
  obtain ⟨t,hl,hw⟩ := hu F W hd
  refine ⟨t,fun x hx a => ?_⟩
  have hp : (x,a) ∈ P := Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩
  rw [← mul_assoc,← mul_assoc]
  exact ⟨(hl x hx).trans_le (hw _ (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨(x,a),hp,rfl⟩))), (hl x hx).trans_le (hw _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x,a),hp,rfl⟩)))⟩

theorem hull_iff [Fintype α] {u : FreeGroup α → ℝ} (hu : Universal u)
    (C : FreeGroup α → Bool) :
    C ∈ hull (minima u) ↔ Independent {x | C x = true} := by
  classical
  constructor
  · intro h x hx a
    have hex : ∀ y, C y = true → ∃ t, x*t ∈ minima u ∧ y*t ∈ minima u := by
      intro y hy
      obtain ⟨t,ht⟩ := h {x,y} (by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact hx
        · exact hy)
      exact ⟨t,ht x (by simp),ht y (by simp)⟩
    constructor <;> intro hy <;> obtain ⟨t,ht,ht'⟩ := hex _ hy <;> rw [mul_assoc] at ht'
    · exact (independent u _ ht a).1 ht'
    · exact (independent u _ ht a).2 ht'
  · intro h F hF
    apply fit hu
    intro x hx a
    exact ⟨fun hy => (h x (hF x hx) a).1 (hF _ hy),
           fun hy => (h x (hF x hx) a).2 (hF _ hy)⟩

theorem density [Fintype α] [Nonempty α] {u : FreeGroup α → ℝ} (hu : Universal u) :
    dmp (minima u) = 1/2 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  apply le_antisymm (edge_bound (a := of a) (fun x hx => (independent u x hx a).1))
  exact parity_lower (parity α) (fun b F hf => fit hu (parity_independent b hf))

end Szemeredi.Tree
