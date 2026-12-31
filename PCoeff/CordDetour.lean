module

public import PCoeff.CordLoop

/-! # Closing a shortcut by a rotation at the missing edge -/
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


theorem detour (hs : Solitary p) (L : End p w B (A++i::(W++j::E)))
    (hv : U.Perm W) (ha : After p.top i m) (hh : Path (Along p) m U j) : False := by
  obtain ⟨X,ht⟩ := L.top
  have hb : p.bottom = pivotRow w B (A++[i]) (W++j::E) := by simp [L.bottom,pivotRow]
  let q : Rows (Fin k) := ⟨X++[w],pivotRow w B (W++j::E) (A++[i])⟩
  have hr : Reach p q := turnT L.valid ht hb
  have hq := hr.valid L.valid
  have hr' : End q w B ((W++j::E)++(A++[i])) := ⟨hq,⟨_,rfl⟩,rfl⟩
  refine barred k (U.length+2) q w j i B _ (E++A) (i::U) (hs.forward hr) hr' ?_
    (by simp) (segment (A:=B++[w]++W) (B:=[]) (by simp [q,pivotRow]) hq.2.1)
    (.step (.inl (show After q.top i m by rw [show q.top = p.top from ht.symm]; exact ha)) (hh.change ?_))
  · let T := j::((E++A)++[i])
    simpa [T] using (List.perm_append_comm (l₁:=T) (l₂:=U)).trans (hv.append_right T)
  intro a hu b he
  have hm := hv.mem_iff.mp hu
  have hc : a ∈ A++i::(W++j::E) := by simp [hm]
  have hn : a ≠ i := by
    have hg := tail_nodup L
    exact fun h ↦ (List.nodup_cons.mp (List.nodup_append'.mp hg).2.1).1
      (List.mem_append.mpr (Or.inl (h ▸ hm)))
  rcases he with h|h
  · exact Or.inl (by rw [show q.top = p.top from ht.symm]; exact h)
  exact Or.inr (spare L.valid.2.1 (fun a ↦ (L.valid.2.2 a).2) hb rfl hq.2.1
    ⟨A,rfl⟩ (distinct L hc) hn h)

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
