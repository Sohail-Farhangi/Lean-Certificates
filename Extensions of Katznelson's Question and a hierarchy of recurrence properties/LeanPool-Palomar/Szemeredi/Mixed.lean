module

public import Szemeredi.Bridge
public import Szemeredi.Common

/-! # Mixed recurrence from two uniform finite ranks and the orbit law

The explicit hypotheses in this file separate the idempotent and invariant-law
inputs from the quantitative finite-products argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Szemeredi
universe u v

variable {G : Type u} [Group G] {X : Type v} [MeasurableSpace X] {k : ℕ}

theorem prefix_mul (a b : G) (j : Fin (k + 1)) :
    prefixMap j (a * b) = prefixMap j a * prefixMap j b := by
  funext i
  simp only [prefixMap, Pi.mul_apply]
  split <;> simp

theorem PSystem.corner_shift (P : PSystem k G X) (A : Set X) (a g : G) :
    P.corner (P.corner A a) g ⊆ P.corner A (a * g) := by
  intro x hx j
  rw [prefix_mul, P.mul]
  exact hx j j

theorem PSystem.corr_shift (P : PSystem k G X) (A : Set X) (a g : G) :
    P.corr (P.corner A a) g ≤ P.corr A (a * g) :=
  measureReal_mono (P.corner_shift A a g)

omit [Group G] in
theorem above_anti (c : G → ℝ) {a b : ℝ} (hab : a ≤ b) : above c b ⊆ above c a :=
  fun _ hg => hab.trans_lt hg

/-- The second rank is used separately for the events indexed by F. -/
theorem rank_common (P : PSystem k G X) {A : Set X} (ha : MeasurableSet A)
    {α t : ℝ} {u m : ℕ} (hu : ∀ B : Set X, MeasurableSet B → α ≤ P.μ.real B →
      IPstar u (above (P.corr B) t)) (F : Finset G) (hm : F.card ≤ m)
    (hf : (↑F : Set G) ⊆ above (P.corr A) α) :
    IPstar (U m u) (common (above (P.corr A) t) F) := by
  refine IPstar.inter F hm (fun a => {g | t < P.corr A (a*g)}) ?_
  intro a haF
  have hma : α ≤ P.μ.real (P.corner A a) := le_of_lt (hf haF)
  exact (hu _ (P.measurableSet_corner ha a) hma).mono
    fun g hg => lt_of_lt_of_le hg (P.corr_shift A a g)

/-- The threshold b is fixed before the order s is chosen. -/
theorem rich_of_ranks [Countable G] (P : PSystem k G X) {A : Set X}
    (ha : MeasurableSet A) (law : HasOrbitLaw (P.corr A))
    {α t b : ℝ} (hb : b < t) (ht : t < α) (hm : α < P.μ.real A)
    {r u : ℕ} (hr : 0 < r) (h₁ : IPstar r (above (P.corr A) α))
    (h₂ : ∀ B : Set X, MeasurableSet B → α ≤ P.μ.real B → IPstar u (above (P.corr B) t)) :
    Rich r (lower r) (fun s => U 2 (max r s)) (fun s => U (2^s) u)
      (fun s => lower (U (2^s) u)) (above (P.corr A) b) := by
  have hsub := above_anti (P.corr A) (hb.trans ht).le
  refine ⟨h₁.mono hsub, ?_, ?_⟩
  · have hd := density_common law {1} hr (hb.trans ht) (by rw [common_one]; exact h₁)
    rwa [common_one] at hd
  intro s _ l hl
  obtain ⟨h,hbl,hlen,hh⟩ := h₁.block (s := s) l hl
  have hf : (↑(fullFP h) : Set G) ⊆ above (P.corr A) α := by
    intro a he
    rcases mem_fullFP.mp he with rfl | he
    · change α < P.corr A 1
      rwa [P.corr_one]
    · exact hh he
  have hi := rank_common P ha h₂ (fullFP h)
    (show (fullFP h).card ≤ 2^s by simpa only [hlen] using card_fullFP h) hf
  exact ⟨h,hbl,hlen,hf.trans hsub,hi.mono (common_mono (above_anti _ hb.le) _),
    density_common law (fullFP h) (U_pos _ _) hb hi⟩

/-- Full uniform quantifiers, including the common threshold for all orders. -/
def UniformMixed (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (r : ℕ) (ε η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ),
    0 < r ∧ 0 < ε ∧ 0 < η ∧ (∀ s, s ≤ R s ∧ 0 < Q s ∧ 0 < γ s) ∧
    ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MeasurableSpace X]
      (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
      Rich r η R Q γ (above (P.corr A) ε)

def CorrelationLaws (k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MeasurableSpace X]
    (P : PSystem k G X) (A : Set X), MeasurableSet A → HasOrbitLaw (P.corr A)

/-- It suffices to know recurrence along the one list of free generators. -/
theorem mixed_reduction_words (h : ∀ δ : ℝ, 0 < δ → WordReturn k δ 0) (hl : CorrelationLaws.{u,v} k)
    (δ : ℝ) (hδ : 0 < δ) : UniformMixed.{u,v} k δ := by
  obtain ⟨r,hr,a,ha,h₁⟩ := uniformIPAt.{u,v} (h δ hδ)
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min ha hδ)
  obtain ⟨u,_,t',ht',h₂⟩ := uniformIPAt.{u,v} (h α hα)
  obtain ⟨t,ht,ht₁⟩ := exists_between (lt_min ht' hα)
  obtain ⟨b,hb,hbt⟩ := exists_between ht
  refine ⟨r,b,lower r,fun s => U 2 (max r s),fun s => U (2^s) u,
    fun s => lower (U (2^s) u),hr,hb,lower_pos _,fun s =>
      ⟨(le_max_right r s).trans (le_U _ _),U_pos _ _,lower_pos _⟩,?_⟩
  intro G _ _ X _ P A hA hm
  apply rich_of_ranks P hA (hl G X P A hA) hbt (lt_min_iff.mp ht₁).2
    ((lt_min_iff.mp hα').2.trans_le hm) hr
  · exact (h₁ G X P A hA hm).mono (above_anti _ (lt_min_iff.mp hα').1.le)
  · intro B hB hmass
    exact (h₂ G X P B hB hmass).mono (above_anti _ (lt_min_iff.mp ht₁).1.le)

/-- Theorem 3.3 reduced to recurrence on the free symbolic system
and existence of invariant orbit laws. -/
theorem mixed_reduction (hi : IdempotentRecurrence k) (hl : CorrelationLaws.{u,v} k)
    (δ : ℝ) (hδ : 0 < δ) : UniformMixed.{u,v} k δ := by
  exact mixed_reduction_words (fun _ hd μ hi' hm => symbolic_return hi μ hi' (hd.trans_le hm))
    hl δ hδ

end Szemeredi
