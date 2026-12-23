module
public import Witness.Times

/-! The compactness argument for the two formulations in Theorem A(1). -/
@[expose] public section
namespace Witness

def ColorReturns (S : Set ℕ) : Prop :=
  ∀ {k : ℕ} (q : Fin k → Time), (∀ i, Admissible (q i)) →
  ∀ {r : ℕ} (c : ℤ → Fin r) (B : ℕ), ∃ n ∈ S, B < n ∧
    ∃ a : ℤ, ∀ i, c (a + q i n) = c a

def OpenReturns (S : Set ℕ) : Prop :=
  ∀ {k : ℕ} (q : Fin k → Time), (∀ i, Admissible (q i)) →
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X] (R : X ≃ₜ X),
    (∀ x, Dense (Set.range (fun n : ℤ => (R ^ n) x))) →
    ∀ W : Set X, IsOpen W → W.Nonempty → ∀ B : ℕ,
      ∃ n ∈ S, B < n ∧ ∃ x ∈ W, ∀ i, (R ^ q i n) x ∈ W

theorem ColorReturns.openReturns {S : Set ℕ} (h : ColorReturns S) : OpenReturns S := by
  classical
  intro k q hq X _ _ _ R hR W ho hW B
  let U := fun n : ℤ => (R ^ n) ⁻¹' W
  have cover : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨_, ⟨n, rfl⟩, hx⟩ := (hR x).exists_mem_open ho hW
    exact Set.mem_iUnion.mpr ⟨n, hx⟩
  obtain ⟨D, hD⟩ := isCompact_univ.elim_finite_subcover U
    (fun n => ho.preimage (R ^ n).continuous) cover
  obtain ⟨x, _⟩ := hW
  have hch (a : ℤ) : ∃ i : D, (R ^ i.val) ((R ^ a) x) ∈ W := by
    obtain ⟨d, hd, hx⟩ := Set.mem_iUnion₂.mp (hD (Set.mem_univ ((R ^ a) x)))
    exact ⟨⟨d, hd⟩, hx⟩
  choose col hcol using hch
  let e := Fintype.equivFin D
  obtain ⟨n, hn, hB, a, ha⟩ := h q hq (fun a => e (col a)) B
  refine ⟨n, hn, hB, _, hcol a, fun i => ?_⟩
  have hc := hcol (a + q i n)
  rw [e.injective (ha i)] at hc
  rw [← Homeomorph.mul_apply, ← zpow_add] at hc
  rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← zpow_add, ← zpow_add,
    show q i n + (col a).val + a = (col a).val + (a + q i n) by abel]
  exact hc

end Witness
