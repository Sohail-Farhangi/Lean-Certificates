module

public import PCoeff.CoilRealm

/-! # Two lists with no jointly increasing pair read in reverse order -/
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


def CommonPair (A B : List (Fin k)) :=
  ∃ i j U V P C D Q, A = U ++ i :: (V ++ j :: P) ∧ B = C ++ i :: (D ++ j :: Q)

theorem opposed (ha : A.Nodup) (hb : B.Nodup) (he : ∀ i, i ∈ A ↔ i ∈ B)
    (hn : ¬CommonPair A B) : B = A.reverse := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons i B => exact (List.not_mem_nil ((he i).mpr List.mem_cons_self)).elim
  | cons i A ih =>
    obtain ⟨C,D,rfl⟩ := List.append_of_mem ((he i).mp List.mem_cons_self)
    obtain ⟨hi,ha⟩ := List.nodup_cons.mp ha
    have h₁ := (List.nodup_append.mp hb).1
    have h₂ : i ∉ C := fun h ↦ hb.disjoint h List.mem_cons_self
    cases D with
    | cons j D =>
      have hj := (List.nodup_cons.mp (List.nodup_append.mp hb).2.1).1
      have hm := (he j).mpr (by simp)
      obtain ⟨U,V,hv⟩ := List.append_of_mem
        ((List.mem_cons.mp hm).resolve_left fun he' ↦ hj (by simp [he']))
      exact (hn ⟨i,j,[],U,V,C,[],D,by simp [hv],rfl⟩).elim
    | nil =>
      rw [List.reverse_cons]
      suffices C = A.reverse by rw [this]
      refine ih ha h₁ ?_ ?_
      · intro j
        by_cases ht : j = i
        · simp [ht,hi,h₂]
        simpa [ht] using he j
      · rintro ⟨d,e,U,V,P,J,K,Q,h₃,h₄⟩
        exact hn ⟨d,e,i::U,V,P,J,K,Q++[i],by simp [h₃],by simp [h₄]⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
