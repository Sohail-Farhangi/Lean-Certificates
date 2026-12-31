module

public import PCoeff.CordInternal

/-! # Changing the initial label of a bottom segment -/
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


theorem middle (hp : p.Valid) (ht : Terminal p.top j) (hb : p.bottom = B++w::C)
    (hc : Terminal C i) (hj : j ∈ C) (hm : m ≠ i)
    (hd : Path (After p.bottom) j (j::D) m) :
    ∃ q F, Reach p q ∧ q.top = p.top ∧ q.bottom = B++w::F ∧ Terminal q.bottom m ∧
      F.Perm C ∧ Retain p.bottom q.bottom j m ∧ Path (After q.bottom) i (i::D) m := by
  obtain ⟨A,E,rfl⟩ := interior_segment hp hb hc hj hm hd
  obtain ⟨X,ht⟩ := ht
  have hs : p.bottom = pivotRow j (B++[w]++A) (D++[m]) (E++[i]) := by simp [pivotRow,hb]
  let q : Rows (Fin k) := ⟨X++[j],pivotRow j (B++[w]++A) (E++[i]) (D++[m])⟩
  have hr : Reach p q := turnT hp ht hs
  have hn := (hr.valid hp).2.1
  refine ⟨q,A++j::((E++[i])++(D++[m])),hr,ht.symm,by simp [q,pivotRow],
    ⟨B++[w]++A++[j]++E++[i]++D,by simp [q,pivotRow]⟩,?_,?_,?_⟩
  · simpa using (List.Perm.cons j
      (List.perm_append_comm (l₁:=E++[i]) (l₂:=D++[m]))).append_left A
  · intro a b h₁ h₂ he
    exact spare hp.2.1 (fun a ↦ (hp.2.2 a).2) hs rfl hn ⟨D,rfl⟩ h₁ h₂ he
  exact segment (A:=B++[w]++A++[j]++E) (B:=[]) (by simp [q,pivotRow]) hn

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
