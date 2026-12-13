module
public import Szemeredi.Results
public import Szemeredi.Main

/-! # Consecutive returns and simultaneous translates of every finite subset

The finite-set quantifier in the proof of Theorem 3.3 is stronger than
merely obtaining simultaneous translates for the selected block products.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Szemeredi
universe u v
variable {X : Type v} [MeasurableSpace X] {G : Type u} [Group G] {k : ℕ}
namespace PSystem

/-- The correlation of a consecutive segment is the intersection of the
corresponding two prefix translates. -/
theorem segment_corr (P : PSystem k G X) {A : Set X} (hA : MeasurableSet A)
    (j : Fin (k+1)) (l : List G) {i t : ℕ} (hi : i ≤ t) :
    let E := fun n => P.T (prefixMap j (l.take n).prod⁻¹) ⁻¹' A
    P.μ.real (E i ∩ E t) = P.pairCorr A j ((l.drop i).take (t-i)).prod := by
  let Q (n : ℕ) := (l.take n).prod
  let E (n : ℕ) := P.T (prefixMap j (Q n)⁻¹) ⁻¹' A
  have hm (n : ℕ) : MeasurableSet (E n) := (P.mp _).measurable hA
  have he : P.T (prefixMap j (Q t)) ⁻¹' (E i ∩ E t) =
      (A ∩ P.T (prefixMap j ((Q i)⁻¹ * Q t)) ⁻¹' A) := by
    ext x
    simp only [E,mem_preimage,mem_inter_iff,← P.mul,← prefixMap_mul,
      inv_mul_cancel,prefixMap_one,P.one]
    exact and_comm
  have hs : (Q i)⁻¹ * Q t = ((l.drop i).take (t-i)).prod := by
    have hl : l.take t = l.take i ++ (l.drop i).take (t-i) := by
      rw [← List.take_add, Nat.add_sub_of_le hi]
    unfold Q
    rw [hl, List.prod_append, inv_mul_cancel_left]
  rw [hs] at he
  exact ((P.mp (prefixMap j (Q t))).measureReal_preimage
    ((hm i).inter (hm t)).nullMeasurableSet).symm.trans (congrArg P.μ.real he)

theorem segment_pair (P : PSystem k G X) {A : Set X} (hA : MeasurableSet A)
    (j : Fin (k+1)) (l : List G) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ P.μ.real A)
    (hr : 2 / δ ≤ ((l.length+1 : ℕ) : ℝ)) :
    ∃ i t : ℕ, i < t ∧ t ≤ l.length ∧ δ^2 / 2 < P.pairCorr A j ((l.drop i).take (t-i)).prod := by
  let E (n : Fin (l.length+1)) := P.T (prefixMap j (l.take n.val).prod⁻¹) ⁻¹' A
  have hm (n) : MeasurableSet (E n) := (P.mp _).measurable hA
  have hd' (n) : P.μ.real (E n) = P.μ.real A :=
    (P.mp _).measureReal_preimage hA.nullMeasurableSet
  have h : P.μ.real A - δ^2/2 < ((l.length+1 : ℕ) : ℝ) * ((P.μ.real A)^2 - δ^2/2) := by
    have hδd := hδ.trans_le hd
    have h1 := (div_le_iff₀ hδ).mp hr
    have hn : 0 ≤ ((l.length+1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hd hn)
    have h3 := mul_le_mul_of_nonneg_right h2 hδd.le
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hd 2) hn
    linarith [sq_pos_of_pos hδ]
  obtain ⟨i,t,hit,hgt⟩ := largeIntersection E hm hd' (Nat.succ_pos _) h
  exact ⟨i,t,hit,Nat.le_of_lt_succ t.isLt,hgt.trans_eq (P.segment_corr hA j l
    (show i.val ≤ t.val from hit.le))⟩

/-- Explicit consecutive-product version of the one-action argument. -/
theorem consecutive_half (P : PSystem 1 G X) {A : Set X} (hA : MeasurableSet A)
    (l : List G) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ P.μ.real A)
    (hr : 2 / δ ≤ ((l.length+1 : ℕ) : ℝ)) :
    ∃ i t : ℕ, i < t ∧ t ≤ l.length ∧ δ^2 / 2 < P.corr A ((l.drop i).take (t-i)).prod := by
  obtain ⟨i,t,hit,ht,hc⟩ := P.segment_pair hA 1 l hδ hd hr
  refine ⟨i,t,hit,ht,hc.trans_eq ?_⟩
  unfold pairCorr corr
  apply congrArg P.μ.real
  ext x
  change _ ↔ ∀ j : Fin 2, P.T (prefixMap j _) x ∈ A
  simp only [Fin.forall_fin_succ,prefixMap_zero,P.one,mem_inter_iff,mem_preimage]
  simp

end PSystem

/-- The claim about every finite subset in §3.4. All thresholds and ranks are
chosen before the group, actions, and events. Only the translate rank depends
on the upper bound for the number of points. -/
theorem every_finite_of_words (h : ∀ δ : ℝ, 0 < δ → WordReturn k δ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (r u : ℕ) (α ε : ℝ), 0 < r ∧ 0 < u ∧ 0 < ε ∧ ε < α ∧ α < δ ∧
      ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MeasurableSpace X]
        (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
        IPstar r (above (P.corr A) α) ∧ lower r ≤ dmp (above (P.corr A) ε) ∧
        ∀ (m : ℕ) (F : Finset G), F.card ≤ m → (↑F : Set G) ⊆ above (P.corr A) α →
          IPstar (U m u) (common (above (P.corr A) ε) F) ∧
            lower (U m u) ≤ dmp (common (above (P.corr A) ε) F) := by
  obtain ⟨r,hr,a,ha,h₁⟩ := uniformIPAt.{u,v} (h δ hδ)
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min ha hδ)
  obtain ⟨u,hu,t',ht',h₂⟩ := uniformIPAt.{u,v} (h α hα)
  obtain ⟨t,ht,ht₁⟩ := exists_between (lt_min ht' hα)
  obtain ⟨ε,hε,he⟩ := exists_between ht
  have he' := he.trans (lt_min_iff.mp ht₁).2
  refine ⟨r,u,α,ε,hr,hu,hε,he',(lt_min_iff.mp hα').2,?_⟩
  intro G _ _ X _ P A hA hmass
  have hi : IPstar r (above (P.corr A) α) :=
    (h₁ G X P A hA hmass).mono (above_anti _ (lt_min_iff.mp hα').1.le)
  have law := P.invariant_orbit_law A hA
  refine ⟨hi,?_,?_⟩
  · have hd := density_common law {1} hr he' (by rw [common_one]; exact hi)
    rwa [common_one] at hd
  intro m F hm hf
  have hs : IPstar (U m u) (common (above (P.corr A) t) F) :=
    rank_common P hA (fun B hB hb => (h₂ G X P B hB hb).mono
      (above_anti _ (lt_min_iff.mp ht₁).1.le)) F hm hf
  exact ⟨hs.mono (common_mono (above_anti _ he.le) _),density_common law F (U_pos _ _) he hs⟩

/-- Every finite subset of the higher threshold set has many common
translates in the fixed lower threshold set. -/
theorem every_finite (k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (r u : ℕ) (α ε : ℝ), 0 < r ∧ 0 < u ∧ 0 < ε ∧ ε < α ∧ α < δ ∧
      ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MeasurableSpace X]
        (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
        IPstar r (above (P.corr A) α) ∧ lower r ≤ dmp (above (P.corr A) ε) ∧
        ∀ (m : ℕ) (F : Finset G), F.card ≤ m → (↑F : Set G) ⊆ above (P.corr A) α →
          IPstar (U m u) (common (above (P.corr A) ε) F) ∧
            lower (U m u) ≤ dmp (common (above (P.corr A) ε) F) :=
  every_finite_of_words (k := k)
    (fun _ h μ hi hm => symbolic_return (symbolic_recurrence k) μ hi (h.trans_le hm)) δ hδ

end Szemeredi
