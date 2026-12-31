module

public import PCoeff.CoilLaid

/-! # Two nonempty disjoint blocks do not form a single reversal -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}


theorem not_one (h : Realm r a b (P++U) (Q++U.reverse))
    (he : P.Perm Q) (hp : P ≠ []) (hu : U ≠ []) :
    Q ++ U.reverse ≠ (P++U).reverse := by
  intro hf
  rw [List.reverse_append] at hf
  obtain ⟨V,d,hv⟩ := peel hu
  rw [hv,List.reverse_append,List.reverse_singleton,List.singleton_append] at hf
  cases Q with
  | nil => exact hp (List.length_eq_zero_iff.mp he.length_eq)
  | cons i Q =>
    have hi : i = d := (List.cons.inj hf).1
    exact h.clean.1.disjoint (he.mem_iff.mpr List.mem_cons_self) (by simp [hi,hv])

end Coil
end Hinge
end Prism
end PMix.Fixed
