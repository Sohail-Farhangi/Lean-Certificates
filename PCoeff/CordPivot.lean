module

public import PCoeff.CordRotate
public import PCoeff.HingeRotate

/-! # Choosing a last letter anywhere on the bottom suffix -/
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


def Retain (A D : List (Fin k)) (w i : Fin k) :=
  ∀ a b, a ≠ w → a ≠ i → After A a b → After D a b

theorem pivot (L : End p w B C) (hi : i ∈ C) :
    ∃ q F, Reach p q ∧ End q w B (F++[i]) ∧ (F++[i]).Perm C ∧
      q.top = p.top ∧ Retain p.bottom q.bottom w i := by
  obtain ⟨A,ht⟩ := L.top
  obtain ⟨U,V,rfl,_⟩ := List.eq_append_cons_of_mem hi
  have hb : p.bottom = pivotRow w B (U++[i]) V := by simp [L.bottom,pivotRow]
  let q : Rows (Fin k) := ⟨A++[w],pivotRow w B V (U++[i])⟩
  have hr : Reach p q := turnT L.valid ht hb
  have hq := hr.valid L.valid
  refine ⟨q,V++U,hr,⟨hq,⟨A,rfl⟩,by simp [q,pivotRow]⟩,?_,ht.symm,?_⟩
  · simpa using (List.perm_append_comm (l₁:=V) (l₂:=U++[i]))
  intro a b h₁ h₂ he
  exact spare L.valid.2.1 (fun a ↦ (L.valid.2.2 a).2) hb rfl hq.2.1 ⟨U,rfl⟩ h₁ h₂ he

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
