module

public import PCoeff.CoilAlign

/-! # An even reversed block has zero mass and zero letters -/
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


theorem alternating (hn : U.Nodup)
    (h : ∀ j ∈ U, t + position U v j + v j + (t + position U v j) = s) :
    t + spanLen U v = if U.length % 2 = 0 then t else s-t := by
  induction U generalizing t with
  | nil => simp [spanLen]
  | cons i U ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have ht := h i List.mem_cons_self
    simp [position] at ht
    have hh : (t + v i) + spanLen U v = if U.length % 2 = 0 then t+v i else s-(t+v i) := by
      apply ih hn
      intro j hj
      have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
      have hv := h j (List.mem_cons_of_mem _ hj)
      simpa only [position,ite_eq_right hji,add_assoc] using hv
    rw [show spanLen (i::U) v = v i + spanLen U v by simp [spanLen],← add_assoc,hh,List.length_cons]
    split_ifs <;> first | omega | linarith

theorem Aligned.silent (h : Aligned U U.reverse v) (hn : U.Nodup) (he : U.length % 2 = 0) :
    ∀ i ∈ U, v i = 0 := by
  have ht := alternating (t:=0) (s:=spanLen U v) (v:=v) hn
    (fun j hj ↦ by simpa only [zero_add] using h.flip_sum hn j hj)
  rw [zero_add,ite_eq_left he] at ht
  intro i hi
  rcases h.shades hn hi with hp|hp <;> linarith only [h.flip_sum hn i hi,ht,hp]

end Coil
end Hinge
end Prism
end PMix.Fixed
