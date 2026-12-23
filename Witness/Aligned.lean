module
public import Witness.Typical
/-! Two large classes with *the same* change in fiber label. -/
@[expose] public section
noncomputable section
namespace Witness.Tower
open Finset Random

def Aligned (E : Offsets) (T : Tile) (r d : ℕ) : Prop :=
  ∃ (θ : Bit) (I J : Finset ℕ), r ≤ 128*I.card ∧ r ≤ 128*J.card ∧
    (∀ i ∈ I, i+d < r ∧ T.color (i+d) - T.color i = θ ∧ E.e i = 0 ∧ E.e (i+d) = 0) ∧
    (∀ i ∈ J, i+d < r ∧ T.color (i+d) - T.color i = θ ∧ E.e i = 0 ∧ E.e (i+d) = 1)

theorem majority (T : Tile) (r d : ℕ) :
    ∃ (θ : Bit) (D : Finset ℕ), D ⊆ indices r d ∧
      (indices r d).card ≤ 2*D.card ∧ ∀ i ∈ D, T.color (i+d) - T.color i = θ := by
  let p := fun i => T.color (i+d) - T.color i = 0
  let A := indices r d
  let I := A.filter p
  let J := A.filter fun i => ¬ p i
  have he : I.card + J.card = A.card := card_filter_add_card_filter_not p
  by_cases h : A.card ≤ 2*I.card
  · exact ⟨0,I,filter_subset _ _,h,fun _ hi => (mem_filter.mp hi).2⟩
  · refine ⟨1,J,filter_subset _ _,show A.card ≤ 2*J.card by omega,?_⟩
    intro i hi
    exact (bit_cases _).resolve_left ((mem_filter.mp hi).2)

theorem aligned_of_typical {T : Tile} {r d : ℕ} {E : Offsets} {δ : ℝ}
    (hr : 12 ≤ r) (hd : d ≤ r/2+1) (he : δ ≤ 1/128)
    {θ : Bit} {D : Finset ℕ} (hs : D ⊆ indices r d)
    (hg : (indices r d).card ≤ 2*D.card) (hl : ∀ i ∈ D, T.color (i+d) - T.color i = θ)
    (ht : Typical E r d δ D) : Aligned E T r d := by
  have hD : (r : ℝ) ≤ 6*D.card := by
    have : r ≤ 6*D.card := by
      unfold indices at hg
      rw [Nat.card_Ico] at hg
      omega
    exact_mod_cast this

  have hm (b : Bool) : r ≤ 128*(pairs E d D false b).card := by
    have hh := (abs_lt.mp (ht false b)).1
    have hu := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) r)
    suffices (r : ℝ) ≤ 128*(pairs E d D false b).card by exact_mod_cast this
    cases b <;> norm_num [prob] at hh ⊢ <;> linarith
  have hh (b : Bool) (i) (hi : i ∈ pairs E d D false b) :
      i+d < r ∧ T.color (i+d) - T.color i = θ ∧ E.e i = 0 ∧ E.e (i+d) = b.toNat := by
    obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
    have := (mem_Ico.mp (hs hi)).2
    exact ⟨by omega,hl _ hi,h1,h2⟩
  exact ⟨θ,_,_,hm false,hm true,hh false,hh true⟩

theorem sampling {δ : ℝ} (hδ : 0 < δ) (he : δ ≤ 1/128)
    {r : ℕ} (hr : 12 ≤ r) (hl : 64 / δ^4 < (r : ℝ)) (T : Tile) :
    ∃ E : Offsets, ∀ d, 0 < d → d ≤ r/2+1 →
      Typical E r d δ (indices r d) ∧ Aligned E T r d := by
  choose θ D hs hg ht using majority T r
  obtain ⟨E,hE⟩ := typical hδ hl D hs
  refine ⟨E,fun d hd hu => ?_⟩
  have h := hE d hd (by omega)
  exact ⟨h.1,aligned_of_typical hr hu he (hs d) (hg d) (ht d) h.2⟩
end Witness.Tower
