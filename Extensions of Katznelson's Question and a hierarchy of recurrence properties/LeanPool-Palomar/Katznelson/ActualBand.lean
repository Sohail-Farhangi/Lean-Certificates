module
public import Katznelson.CommonMaximum
public import Katznelson.RankResult

/-! Applying the product theorem directly to the same ranks as in Lemma C.1. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open Switches Channels Finset

theorem recast {X T : Type} [AddCommGroup X] [Fintype T]
    {B M : ℕ} {s : Fin M → T → X} {β : ℝ}
    (h : Fair s β) (eq : B = M) : Fair (fun i : Fin B => s (i.cast eq)) β := by
  subst M
  exact h

variable {L : Type} {I : L → Type} {B : ∀ l, I l → ℕ}
    {w : ∀ l, ∀ i, Fin (B l i) → ℕ}
    {β : ∀ l, I l → ℝ} {K U : L → ℕ} {δ : L → ℝ} {M : ℕ}
    (C : ∀ l, Kit (B l) (w l) (β l) (K l) (U l) (δ l))
    (i : ∀ l, I l)

abbrev maskAt (l : L) := (C l).Y (i l)
def localStep (eq : ∀ l, M = B l (i l)) (l : L) (b : Fin M) :=
  ((C l).data (i l)).step (b.cast (eq l))

/-- Ranks may have different channel sets; only the band count of the
selected channel must agree. There is no extra graph coordinate here. -/
theorem common_band [Fintype L] [Nonempty L] [DecidableEq L]
    (eq : ∀ l, M = B l (i l)) (hp : ∀ l, 0 < β l (i l)) (hn : 0 < M) :
    let b := univ.sup' univ_nonempty (fun l => β l (i l))
    let moves := mixed (Channels.simultaneous (localStep C i eq))
    (∀ f : (∀ l, maskAt C i l) → ℂ, f ≠ 0 → ∀ a : ℂ, (∀ x,
      mean (fun j => f (x + moves j)) = a * f x) →
      ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖a-r‖ ≤ 1/(M:ℝ)+b) ∧
    (∀ A : Finset (∀ l, maskAt C i l), (∀ x ∈ A, ∀ y ∈ A, ¬edges moves x y) →
      (A.card:ℝ) ≤ Fintype.card (∀ l, maskAt C i l) * ((1/(M:ℝ)+b)/(1+(1/(M:ℝ)+b)))) :=
  common_max (s := localStep C i eq) (β := fun l => β l (i l))
    (fun l => recast ((C l).data (i l)).fair (eq l)) hp hn


open Palette
open scoped Real

/-- The local formulas do not depend on any other channel address. -/
theorem local_data {J : Type} {N : J → ℕ} {v : ∀ j, Fin (N j) → ℕ}
    {γ : J → ℝ} {k u : ℕ} {d : ℝ} (D : Kit N v γ k u d)
    (x : D.X) (y : D.MasksAt) :
    (D.bad x y = true ↔ ∀ j b, scores (D.board x y j) b < 2) ∧
    ∀ j, (∀ z : D.MasksAt, z j = y j → D.board x z j = D.board x y j) ∧
      ∀ b, let f := D.board x y j
        scores f b ∈ Set.Icc (0:ℝ) 6 ∧ ‖phase f b‖ = 1 ∧
        theta f b = π/2 * min 1 (max 0 (3 - crest (scores f) b)) := by
  refine ⟨light_iff _,fun j => ⟨fun z hz => ?_,fun b => ?_⟩⟩
  · exact congrArg ((D.data j).line x) hz
  exact ⟨(D.data j).range x (y j) b,phase_unit _ _,rfl⟩

/-- If an angle is not positive, the coefficient of that phase is zero
and the entire gate is independent of which value the phase takes. -/
theorem no_weight {n : ℕ} (f : Line n) (b : Fin n) (h : ¬ 0 < theta f b) :
    Real.sin (theta f b) = 0 ∧ ∀ u v w : Spin,
      gate (angle (scores f) b) u w = gate (angle (scores f) b) v w := by
  have hz : theta f b = 0 :=
    le_antisymm (le_of_not_gt h) (angle (scores f) b).property.1
  have eq : angle (scores f) b = shut := Subtype.ext hz
  rw [hz,Real.sin_zero,eq]
  exact ⟨rfl,gate_shut⟩

end Katznelson.Paper
end
