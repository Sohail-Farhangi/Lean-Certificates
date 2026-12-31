module

public import PCoeff.CordBottom

/-! # Transporting a signed path through an exchange of the rows -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}

open Defect.Riding Defect.Riding.Ports


theorem liftGuide (ht : Terminal p.top w) (hb : q.bottom = p.top)
    (hr : Retain p.bottom q.top w j)
    (hw : w ∉ U) (hj : j ∉ U) : Guide p q z (· < 0) U := by
  intro l hl m a he
  have h₁ : l ≠ w := fun h ↦ hw (h ▸ hl)
  have h₂ : l ≠ j := fun h ↦ hj (h ▸ hl)
  rcases he with ⟨_,h⟩|⟨h,h'|⟨h',_⟩⟩
  · exact .inr (hr l m h₁ h₂ h)
  · exact .inl ⟨h,hb.symm ▸ h'⟩
  exact (h₁ (last_unique h' ht)).elim

theorem topPrefix (hp : p.Valid) (ht : Terminal p.top w) (hj : j ≠ w) :
    ∃ A E, p.top = A++j::(E++[w]) := by
  obtain ⟨X,hX⟩ := ht
  have hh := (hp.2.2 j).1
  simp only [hX,List.mem_append,List.mem_singleton,hj,or_false] at hh
  obtain ⟨A,E,rfl,_⟩ := List.eq_append_cons_of_mem hh
  exact ⟨A,E,by simp [hX]⟩

theorem prefixDiff (hp : p.Valid) (ht : p.top = A++j::(E++[w])) :
    left p w - left p j = vector (j::E) := by
  have hn := hp.1
  unfold left
  rw [ht] at hn ⊢
  rw [rowPrior hn]
  have he : A++j::(E++[w]) = (A++j::E)++w::[] := by simp
  rw [he,rowPrior (he ▸ hn),append_vector,add_sub_cancel_left]

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
