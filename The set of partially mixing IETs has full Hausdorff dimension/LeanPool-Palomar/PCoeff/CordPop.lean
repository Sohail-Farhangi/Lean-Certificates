module

public import PCoeff.CordPivot

/-! # Removing a successor while keeping the old last letter visible -/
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


theorem takeLast (h : Terminal (A++B) w) (hb : B ≠ []) : Terminal B w := by
  have hh : ∃ D x, B = D++[x] := by
    cases he : B.reverse with
    | nil => exact (hb (by simpa using he)).elim
    | cons x D => exact ⟨D.reverse,x,by simpa using congrArg List.reverse he⟩
  obtain ⟨D,x,rfl⟩ := hh
  have he := Defect.Riding.Ports.last_unique h
    (show Terminal (A++(D++[x])) x from ⟨A++D,by simp⟩)
  exact ⟨D,by rw [he]⟩

theorem pop (hp : p.Valid) (ha : Terminal p.top w) (hb : Terminal p.bottom i)
    (he : After p.top i j) (hj : j ≠ w) :
    ∃ q, Reach p q ∧ (∃ L, q.top = L++[w,j]) ∧ q.bottom = p.bottom ∧
      Retain p.top q.top i j := by
  obtain ⟨H,hb⟩ := hb
  obtain ⟨A,B,hs,_⟩ := List.eq_append_cons_of_mem (hp.2.2 i).1
  obtain ⟨D,rfl⟩ := adjacent (i:=i) (j:=j) (A:=A) (B:=B) (hs ▸ hp.1)
    (fun a ↦ hs ▸ (hp.2.2 a).1) (hs ▸ he)
  have hd : D ≠ [] := by
    intro hz
    subst D
    exact hj (Defect.Riding.Ports.last_unique ⟨A++[i],by simp [hs]⟩ ha)
  have hh : p.top = (A++[i,j])++D := by simp [hs]
  obtain ⟨E,rfl⟩ := takeLast (A:=A++[i,j]) (w:=w) (hh ▸ ha) hd
  have ht : p.top = pivotRow i A [j] (E++[w]) := hs
  have hr := turnB hp (C:=[j]) (D:=E++[w]) ht hb
  refine ⟨_,hr,⟨A++[i]++E,by simp⟩,hb.symm,?_⟩
  intro a b h₁ h₂ hh'
  exact spare hp.1 (fun a ↦ (hp.2.2 a).1) ht rfl (hr.valid hp).1 ⟨[],rfl⟩ h₁ h₂ hh'

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
