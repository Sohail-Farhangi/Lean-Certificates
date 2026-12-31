module

public import PMix.Selected
public import PMix.NullBranch

/-! # Reduction to countable full sections and dynamical tests (§§4–6)

Unlike the original small-loss criterion, this version asks for no
preselected finite dictionary, dimension estimate or coding measure.
It is still a conditional theorem: a section, law of rare failures and
dynamical conclusion for each survivor must be established.
-/
@[expose] public section
noncomputable section
open PMix.Tree PMix.SectionMap MeasureTheory
open scoped ENNReal
namespace PMix

structure Section (n : ℕ) where
  I : Type
  count : Countable I
  S : Branches I (Fin (n+2) → ℝ)
  A : I → Matrix (Fin (n+2)) (Fin (n+2)) ℝ
  δ : ℝ
  c : ℝ
  H : S.LinearBranches A δ
  G : S.UniformRows A c δ
  hu : 0 < coneVolume (n+2) S.base
  cover : S.base ≤ᵐ[coneNormal S.base] ⋃ i, S.U [i]
  initial : Matrix (Fin (n+2)) (Fin (n+2)) ℝ
  inv : IsUnit initial
  col : ∀ j, 0 < ∑ i, initial i j
  norm : ∀ x ∈ S.base, Normalized (project initial x)

namespace Section

variable {n : ℕ} (U : Section n)

abbrev Words (d : ℕ) := {w : List U.I // w.length = d}

def select {d : ℕ} {hd : 0 < d} {F : Finset (U.Words d)}
    (L : (U.S.blocks d hd).Selection (coneNormal U.S.base) F)
    (p : U.Words d) (hp : p ∈ F) : Family n L.m :=
  L.family U.H U.G U.hu (L.index p hp) U.initial U.inv U.col U.norm

/-- Long elementary blocks, including the desired period and the
particular words needed in the estimates. -/
def good : Prop :=
  ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ ∃ (hd : 0 < d)
    (F : Finset (U.Words d)) (p : U.Words d) (hp : p ∈ F),
    ∀ L : (U.S.blocks d hd).Selection (coneNormal U.S.base) F, (U.select L p hp).verified

theorem at_scale (h : U.good) (N : ℕ) :
    ∃ m : ℕ, ∃ F : Family n m,
      Real.log (2 * F.L.D) ≤ Real.log (2 * U.δ⁻¹ ^ (n+2)) ∧
      -Real.log (1-U.c) * N ≤ F.a ∧ F.verified := by
  have : Countable U.I := U.count
  obtain ⟨d,hNd,hd,F,p,hp,hv⟩ := h N
  obtain ⟨L⟩ := U.H.exists_block_selection U.hu U.cover hd F
  exact ⟨L.m, U.select L p hp, le_rfl,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNd) U.G.rate.le, hv L⟩

end Section

/-- Open obligation. The countable sections and the tests have to be
constructed, not merely postulated. -/
def GoodSections : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∃ U : Section n, U.good

theorem scales_of_sections (H : GoodSections) : FamiliesAtScale := by
  intro n hn he
  obtain ⟨U,hU⟩ := H n hn he
  exact ⟨_,_,U.G.rate,U.at_scale hU⟩

theorem theoremA_of_sections (H : GoodSections) : TheoremA :=
  theoremA_of_scales (scales_of_sections H)

end PMix
