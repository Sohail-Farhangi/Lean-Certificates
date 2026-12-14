module

public import NilBohr.FiniteVanDerWaerden
public import NilBohr.CanonicalRepresentative
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Uniform finite coloring of centered boxes

The finite alphabet depends only on the dimension and the requested side
length. Applying the finite van der Waerden theorem therefore gives a bound
chosen before the sequence of canonical representatives.
-/

@[expose] public section

noncomputable section

namespace NilBohr.BoxColoring

variable {ι : Type*}

def binCount (ξ : ℝ) : ℕ := Nat.floor (1 / ξ) + 1

theorem bin_lt_binCount (ξ : ℝ) (hξ : 0 < ξ) (x : ℝ)
    (hx : x ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) :
    Nat.floor ((x + 1 / 2) / ξ) < binCount ξ := by
  have hratio : (x + 1 / 2) / ξ ≤ 1 / ξ :=
    (div_le_div_iff_of_pos_right hξ).mpr (by linarith [hx.2])
  have hf := Nat.floor_mono hratio
  dsimp [binCount]
  omega

def smallBoxColor (ξ : ℝ) (hξ : 0 < ξ) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) :
    ι → Fin (binCount ξ) :=
  fun i => ⟨Nat.floor ((x i + 1 / 2) / ξ), bin_lt_binCount ξ hξ (x i) (hx i)⟩

def lowerCorner (ξ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => (Nat.floor ((x i + 1 / 2) / ξ) : ℝ) * ξ - 1 / 2

theorem mem_bin (ξ : ℝ) (hξ : 0 < ξ) (x : ℝ) (hx : -(1 / 2 : ℝ) ≤ x) :
    x ∈ Set.Ico ((Nat.floor ((x + 1 / 2) / ξ) : ℝ) * ξ - 1 / 2)
      ((Nat.floor ((x + 1 / 2) / ξ) : ℝ) * ξ - 1 / 2 + ξ) := by
  have hnonneg : 0 ≤ (x + 1 / 2) / ξ := div_nonneg (by linarith) hξ.le
  have hlo := (le_div_iff₀ hξ).mp (Nat.floor_le hnonneg)
  have hhi := (div_lt_iff₀ hξ).mp (Nat.lt_floor_add_one ((x + 1 / 2) / ξ))
  constructor <;> nlinarith

theorem same_color_mem_common_box (ξ : ℝ) (hξ : 0 < ξ) (x y : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2))
    (hy : ∀ i, y i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2))
    (hcolor : smallBoxColor ξ hξ y hy = smallBoxColor ξ hξ x hx) :
    ∀ i, y i ∈ Set.Icc (lowerCorner ξ x i) (lowerCorner ξ x i + ξ) := by
  intro i
  have heq := congrArg Fin.val (congrFun hcolor i)
  change Nat.floor ((y i + 1 / 2) / ξ) = Nat.floor ((x i + 1 / 2) / ξ) at heq
  have hmem := mem_bin ξ hξ (y i) (hy i).1
  rw [heq] at hmem
  exact ⟨hmem.1, hmem.2.le⟩

/-- A single finite length works for every sequence in a centered cube.
The extracted progression has positive step and lies entirely below that
length, and all its points lie in one coordinate box of side `ξ`. -/
theorem uniform_small_box_progression [Finite ι] (ξ : ℝ) (hξ : 0 < ξ)
    (M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ f : ℕ → ι → ℝ,
      (∀ t i, f t i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) →
      ∃ b q : ℕ, 0 < q ∧ b + (M - 1) * q < W ∧
        ∃ lo : ι → ℝ, ∀ j < M, ∀ i,
          f (b + j * q) i ∈ Set.Icc (lo i) (lo i + ξ) := by
  classical
  obtain ⟨W, hW, hmono⟩ := finite_vanDerWaerden (ι → Fin (binCount ξ)) M hM
  refine ⟨W, hW, ?_⟩
  intro f hf
  let c : ℕ → (ι → Fin (binCount ξ)) := fun t => smallBoxColor ξ hξ (f t) (hf t)
  obtain ⟨b, q, hq, hbound, hcolor⟩ := hmono c
  refine ⟨b, q, hq, hbound, lowerCorner ξ (f b), ?_⟩
  intro j hj
  exact same_color_mem_common_box ξ hξ (f b) (f (b + j * q))
    (hf b) (hf (b + j * q)) (hcolor j hj)

end NilBohr.BoxColoring
