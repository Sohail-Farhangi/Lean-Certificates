module

public import PCoeff.SplitPrice
public import PCoeff.EdgeLoss
public import PCoeff.EdgeMeas

/-! # Reading comparisons at their starting points -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


def works (p : Rows (Fin k)) (x f : Fin k → ℝ) :=
  {a : ℝ | ∃ b, Match p x f a b}

def fails (p : Rows (Fin k)) (x f : Fin k → ℝ) := base x \ works p x f

def missed (p : Rows (Fin k)) (x f : Fin k → ℝ) := volume.real (fails p x f)

theorem start_end (hp : p.Valid) (hx : ∀ i, 0 < x i) (h : Match p x f a b) :
    a ∈ base x ∧ b ∈ base x ∧ b = a + p.jump x ⬝ᵥ f := by
  obtain ⟨U,hn,hu,hf⟩ := h
  have he := endpoint hp hx hu
  rw [jump_eq hp hf] at he
  refine ⟨?_,?_,he⟩
  · cases U with
    | nil => contradiction
    | cons i U =>
      rw [follows] at hu
      exact piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i hu.1
  cases U with
  | nil => contradiction
  | cons i U =>
    rw [follows] at hu
    have h₁ := hp.iet_mem hx hu.1
    have hh : ∀ V : List (Fin k), ∀ t, t ∈ base x → follows p x V t b → b ∈ base x := by
      intro V
      induction V with
      | nil => rintro t ht (rfl : t = b); exact ht
      | cons j V hv =>
        intro t _ hg
        rw [follows] at hg
        exact hv _ (hp.iet_mem hx hg.1) hg.2
    exact hh U _ h₁ hu.2

theorem works_iff (hp : p.Valid) (hx : ∀ i, 0 < x i) (hs : s = p.jump x ⬝ᵥ f) :
    a ∈ works p x f ↔ a + max s 0 ∈ good p x f s := by
  have he : first s (a + max s 0) = a := add_sub_cancel_right _ _
  have ht : last s (a + max s 0) = a + s := (diff s _).trans (congrArg (· + s) he)
  simp only [works,good,mem_ofPred_eq,he,ht]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨ha,hb',rfl⟩ := start_end hp hx hb
    rw [hs]
    exact ⟨ha,hb',hb⟩
  exact fun h ↦ ⟨_,h.2.2⟩

end Traverse
end PMix.Fixed
