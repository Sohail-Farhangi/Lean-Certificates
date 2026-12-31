module

public import PCoeff.CoilRestrict

/-! # The two prefix values with silent letters left in place -/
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

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}


theorem tones (hn : L.Nodup) (hi : i ∈ L) (ht : t = 0 ∨ t = s)
    (hv : ∀ j ∈ L, v j ≠ 0 → t + position L v j + v j + (t + position L v j) = s) :
    t + position L v i = 0 ∨ t + position L v i = s := by
  induction L generalizing t with
  | nil => contradiction
  | cons j L ih =>
    obtain ⟨h₀,hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with rfl|hi
    · simpa only [position,↓reduceIte,add_zero] using ht
    have hij : i ≠ j := fun h ↦ h₀ (h ▸ hi)
    rw [position,ite_eq_right hij,← add_assoc]
    apply ih hn hi
    · by_cases hj : v j = 0
      · simpa [hj] using ht
      have h₁ := hv j List.mem_cons_self hj
      simp only [position,↓reduceIte,add_zero] at h₁
      rcases ht with ht|ht
      · right; linarith
      left; linarith
    intro l hl hn'
    have h₂ := hv l (List.mem_cons_of_mem _ hl) hn'
    have hlj : l ≠ j := fun h ↦ h₀ (h ▸ hl)
    rw [position,ite_eq_right hlj] at h₂
    linarith

end Coil
end Hinge
end Prism
end PMix.Fixed
