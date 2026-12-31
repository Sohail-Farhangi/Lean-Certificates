module

public import PCoeff.CordPop

/-! # Inserting the top terminal after a prescribed bottom winner -/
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


theorem put (hp : p.Valid) (ht : p.top = A++[w,j]) (hb : Terminal p.bottom i)
    (hi : i ≠ w) (hj : i ≠ j) (he : After p.top i o) :
    ∃ q, Reach p q ∧ Terminal q.top w ∧ q.bottom = p.bottom ∧
      Retain p.top q.top i w ∧ After q.top i j ∧ After q.top j o := by
  obtain ⟨H,hb⟩ := hb
  have hm := (hp.2.2 i).1
  simp only [ht,List.mem_append,List.mem_cons,List.not_mem_nil,hi,hj,or_false] at hm
  obtain ⟨B,C,rfl,_⟩ := List.eq_append_cons_of_mem hm
  have hs : p.top = pivotRow i B (C++[w]) [j] := by simp [ht,pivotRow]
  have hr := turnB hp (C:=C++[w]) (D:=[j]) hs hb
  have hn := (hr.valid hp).1
  refine ⟨_,hr,⟨B++i::j::C,by simp⟩,hb.symm,?_,nextOf hn,?_⟩
  · intro m n h₁ h₂ he'
    exact spare hp.1 (fun a ↦ (hp.2.2 a).1) hs rfl hn ⟨C,rfl⟩ h₁ h₂ he'
  change After (B++i::j::(C++[w])) j o
  change (B++i::j::(C++[w])).Nodup at hn
  have hy : p.top = B++i::((C++[w])++[j]) := hs
  obtain ⟨D,hd⟩ := adjacent (A:=B) (i:=i) (B:=(C++[w])++[j]) (j:=o)
    (hy ▸ hp.1) (fun a ↦ hy ▸ (hp.2.2 a).1) (hy ▸ he)
  rw [← List.singleton_append (x:=i),← List.append_assoc] at hn ⊢
  cases hs' : C++[w] with
  | nil => simp at hs'
  | cons n M =>
    rw [hs',List.cons_append] at hd
    rw [hs'] at hn
    rw [← (List.cons.inj hd).1]
    exact nextOf hn

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
