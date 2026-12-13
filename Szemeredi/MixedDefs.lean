module

public import Szemeredi.Correspondence
public import Szemeredi.Blocks

/-! # Ordered blocks and the set of common right translates -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Szemeredi

theorem dmp_mono {S : Type*} [Monoid S] [Countable S] {A B : Set S} (h : A ⊆ B) :
    dmp A ≤ dmp B := by
  obtain ⟨μ,hi,hm,_⟩ := attaining A
  rw [← hm]
  apply name_bound (μ : Measure (hull A)) (shift A) (shift_one A) (shift_mul A) hi
    (hit_clopen A).isClosed.measurableSet
  intro x F hF
  apply hull_mono h x.property F
  intro s hs
  have hh := hF s hs
  change x.val (1 * s) = true at hh
  rwa [one_mul] at hh

variable {G : Type*} [Group G]

def common (N : Set G) (F : Finset G) : Set G := {g | ∀ a ∈ F, a * g ∈ N}

theorem common_mono {N D : Set G} (h : N ⊆ D) (F : Finset G) :
    common N F ⊆ common D F := fun _ hg a ha => h (hg a ha)

@[simp] theorem common_one (N : Set G) : common N {1} = N := by
  ext g
  simp [common]

/-- Ordered blocks and a single set of good base points for all their products. -/
def Mixed (s r q : ℕ) (γ : ℝ) (N : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ h : List G,
    Blocks l h ∧ h.length = s ∧ (↑(fullFP h) : Set G) ⊆ N ∧
    IPstar q (common N (fullFP h)) ∧ γ ≤ dmp (common N (fullFP h))

def Rich (r : ℕ) (η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ) (N : Set G) : Prop :=
  IPstar r N ∧ η ≤ dmp N ∧ ∀ s : ℕ, 0 < s → Mixed s (R s) (Q s) (γ s) N

variable [Countable G] {N D : Set G} {r q s : ℕ}

theorem Mixed.mono {γ : ℝ} (hn : Mixed s r q γ N) (h : N ⊆ D) : Mixed s r q γ D := by
  intro l hl
  obtain ⟨t,hb,ht,hs,hi,hd⟩ := hn l hl
  exact ⟨t,hb,ht,hs.trans h,hi.mono (common_mono h _),hd.trans (dmp_mono (common_mono h _))⟩

theorem Rich.mono {η : ℝ} {R Q : ℕ → ℕ} {γ : ℕ → ℝ}
    (hn : Rich r η R Q γ N) (h : N ⊆ D) : Rich r η R Q γ D :=
  ⟨hn.1.mono h, hn.2.1.trans (dmp_mono h), fun s hs => (hn.2.2 s hs).mono h⟩

end Szemeredi
