module

public import PCoeff.CoilInner

/-! # Removing letters on which a vector vanishes -/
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


theorem restrict_list (h : L.Sublist X) (hn : X.Nodup)
    (hv : ∀ i ∈ X, i ∉ L → v i = 0) :
    spanLen L v = spanLen X v ∧ ∀ i ∈ L, position L v i = position X v i := by
  induction h with
  | slnil => simp
  | @cons X L j h ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
    have he := hv j List.mem_cons_self (fun ht ↦ hj (h.subset ht))
    obtain ⟨hm,hp⟩ := ih hn (fun i hi ↦ hv i (List.mem_cons_of_mem _ hi))
    refine ⟨by rw [hm]; simp [spanLen,he],?_⟩
    intro i hi
    have hij : i ≠ j := fun he ↦ hj (h.subset (he ▸ hi))
    rw [position,ite_eq_right hij,he,zero_add,hp i hi]
  | @cons_cons X L j h ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
    have hn' (i) (hi : i ∈ L) : i ≠ j := fun he ↦ hj (he ▸ hi)
    obtain ⟨hm,hp⟩ := ih hn (fun i hi he ↦ hv i (List.mem_cons_of_mem _ hi)
      (fun hi' ↦ he ((List.mem_cons.mp hi').resolve_left (hn' i hi))))
    refine ⟨by simpa [spanLen] using hm,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · simp [position]
    simp only [position,hp i hi]

end Coil
end Hinge
end Prism
end PMix.Fixed
