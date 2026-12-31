module

public import PCoeff.CordGuideLift
public import PCoeff.CordSwap

/-! # Starting at a suffix label forces upper travel -/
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


theorem missing (L : End q j A (E++[w])) (hv : U.Perm E) :
    w ∉ U ∧ j ∉ U := by
  constructor
  · intro hw
    exact (tail_nodup L).disjoint (hv.mem_iff.mp hw) (by simp)
  intro hj
  exact clear L (List.mem_append.mpr (Or.inl (hv.mem_iff.mp hj)))

theorem liftUpper (hs : Solitary q) (ht : Terminal p.top w)
    (L : End q j A (E++[w])) (hv : U.Perm E)
    (hb : q.bottom = p.top) (hr : Retain p.bottom q.top w j)
    (h : Sail p z n a U w) (hh : vector U = left p w - left p n) :
    Plain p.top z (· < 0) n a U w := by
  obtain ⟨hw,hj⟩ := missing L hv
  have hh' : vector U = right q w - right q n := by
    unfold right; rw [hb]; exact hh
  exact hb ▸ enclosed hs L h (liftGuide ht hb hr hw hj)
    (fun _ ha ↦ List.mem_append.mpr (Or.inl (hv.mem_iff.mp ha))) hh'

theorem upper (hs : Solitary p) (L : End p w B C) (hj : j ∈ C)
    (h : Sail p z j a U w) (hu : vector U = left p w - left p j) :
    Plain p.top z (· < 0) j a U w := by
  have hy := distinct L hj
  obtain ⟨X,E,hX⟩ := topPrefix L.valid L.top hy
  obtain ⟨A,D,rfl,_⟩ := List.eq_append_cons_of_mem hj
  obtain ⟨q,hq,Lq,hb,ht,hr⟩ := swap hs L hX
  cases h with
  | stay => contradiction
  | @step _ n _ _ U hn h =>
    have hv : U.Perm E := List.Perm.cons_inv (perm_of (hu.trans (prefixDiff L.valid hX)))
    rcases hn with ⟨_,he⟩|⟨ha,he|⟨hh,_⟩⟩
    · have hy' : p.bottom = (B++[w]++A)++j::D := by simp [L.bottom]
      obtain ⟨W,rfl⟩ := adjacent (A:=B++[w]++A) (i:=j) (B:=D) (j:=n)
        (hy' ▸ L.valid.2.1) (fun t ↦ hy' ▸ (L.valid.2.2 t).2) (hy' ▸ he)
      have ha : After q.top w n := by
        have hh : q.top = B++w::n::(W++(A++[j])) := ht
        rw [hh]
        exact nextOf (hh ▸ Lq.valid.1)
      obtain ⟨hw,hj⟩ := missing Lq hv
      have hp := (liftGuide L.top hb hr hw hj (z:=z)).follows h
      exact (noLoop hq Lq ((hv.cons w).trans (List.perm_append_comm (l₁:=[w]) (l₂:=E)))
        (by simp) (.step (.inl ha) hp)).elim
    · exact .step ha he (liftUpper hq L.top Lq hv hb hr h (remainder he hu))
    exact (hy (last_unique hh L.top)).elim

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
