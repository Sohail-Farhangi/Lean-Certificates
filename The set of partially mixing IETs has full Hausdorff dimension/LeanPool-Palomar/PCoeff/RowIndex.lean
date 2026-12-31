module

public import PCoeff.InitialOrder

/-! # Relabelling any full row by its rank permutation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}


theorem enumerate (hn : A.Nodup) (ha : ∀ j, j ∈ A) :
    ∃ σ : Equiv.Perm (Fin k), (List.finRange k).map σ = A := by
  have hl : A.length = k := by
    have hs : A.toFinset = Finset.univ := by ext; simp [ha]
    rw [← List.toFinset_card_of_nodup hn,hs,Finset.card_univ,Fintype.card_fin]
  let f (i : Fin k) := A[i.val]'(hl.symm ▸ i.isLt)
  have hf : (List.finRange k).map f = A := by
    apply List.ext_getElem
    · simp [hl]
    intro i hi hj
    simp [f]
  have he : Function.Surjective f := by
    intro j
    have hj := ha j
    rw [← hf] at hj
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hj
    exact ⟨i,hi⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp he),hf⟩

theorem index_position (σ : Equiv.Perm (Fin k)) (A : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) :
    position (A.map σ) x (σ i) = position A (x ∘ σ) i := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [position,ih]

end Order

end PMix.Fixed
