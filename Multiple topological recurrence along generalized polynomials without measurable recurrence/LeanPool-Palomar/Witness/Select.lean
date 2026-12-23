module
public import Witness.OdoKron
/-! Passing to a fast cofinal subsequence preserves the given system. -/
@[expose] public section
noncomputable section
namespace Witness.Clock
open MeasureTheory MeasurableSpace Filter
variable {X : Type*} [m : MeasurableSpace X] (C : Clock X)

def select (u : ℕ → ℕ) (hu : StrictMono u) : Clock X where
  R := C.R
  P := C.P ∘ u
  positive j := C.positive _
  grows := C.grows.comp hu.tendsto_atTop
  divides e := C.divides (hu.monotone e)
  read j := C.read (u j)
  measurable j := C.measurable _
  bound j := C.bound _
  compatible e := C.compatible (hu.monotone e)
  rotates j := C.rotates _
  generates := by
    apply le_antisymm
    · apply le_trans (le_of_eq C.exhausts.generates)
      apply generateFrom_le
      rintro _ ⟨j,B,rfl⟩
      refine measurableSet_generateFrom ⟨j,(fun n => n % C.P j) ⁻¹' B,?_⟩
      ext x
      simp only [Set.mem_preimage,C.compatible (show j ≤ u j from hu.id_le j)]
    · apply generateFrom_le
      rintro _ ⟨j,B,rfl⟩
      exact C.exhausts.meas ⟨u j,B,rfl⟩

/-- The lower bound can depend on the previous period. -/
theorem choose_fast (init : ℕ) (demand : ℕ → ℕ → ℕ) :
    ∃ (u : ℕ → ℕ) (hu : StrictMono u), init ≤ C.P (u 0) ∧
      ∀ j, demand j (C.P (u j)) ≤ (C.select u hu).radix j := by

  obtain ⟨k,hk⟩ := (C.grows.eventually (eventually_ge_atTop init)).exists
  have h (j i : ℕ) : ∃ k, i < k ∧ demand j (C.P i) * C.P i ≤ C.P k :=
    ((eventually_gt_atTop i).and (C.grows.eventually (eventually_ge_atTop _))).exists
  choose g hg hg' using h
  let u : ℕ → ℕ := Nat.rec k g
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun j => hg j (u j)
  refine ⟨u,hu,hk,fun j => ?_⟩
  exact (Nat.le_div_iff_mul_le (C.positive (u j))).mpr (hg' j (u j))

theorem placement {η : ℝ} {ε : ℕ → ℝ} {T : ℕ → Tile} (he : Budget ε η)
    (ht : ∀ j, Accurate (T j) (ε j)) (init : ℕ) (demand : ℕ → ℕ → ℕ) :
    ∃ (u : ℕ → ℕ) (hu : StrictMono u), Placed (C.select u hu) T ε η ∧
      init ≤ C.P (u 0) ∧ ∀ j, demand j (C.P (u j)) ≤ (C.select u hu).radix j := by
  choose b hb using fun j => exists_nat_gt (((T j).len : ℝ) / ε j)
  obtain ⟨u,hu,h0,hr⟩ := C.choose_fast init (fun j p => max (b j) (demand j p))
  refine ⟨u,hu,⟨he,ht,?_⟩,h0,fun j => (le_max_right _ _).trans (hr j)⟩
  intro j
  rw [mul_comm]
  exact (div_lt_iff₀ (he.positive j)).mp
    ((hb j).trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans (hr j))))
end Witness.Clock
