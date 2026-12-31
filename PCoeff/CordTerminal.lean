module

public import PCoeff.CordUpper
public import PCoeff.CordVia
public import PCoeff.PortsWrap

/-! # Only a genuine terminal wrap can carry the extra letter -/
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


theorem terminal (hs : Solitary p) (L : End p w B C) (hj : j ∈ C)
    (h : Sail p z w a U w) (hu : vector U = height p (point j)) :
    Terminal p.bottom j ∧ a-z w < 0 := by
  obtain ⟨X,E,hX⟩ := topPrefix L.valid L.top (distinct L hj)
  obtain ⟨A,D,rfl,_⟩ := List.eq_append_cons_of_mem hj
  have hb : p.bottom = pivotRow w B (A++[j]) D := by simp [L.bottom,pivotRow]
  have hy : p.bottom = (B++[w]++A)++j::D := by simp [L.bottom]
  have hp := suffix_vectors L.valid hX hy hu
  obtain ⟨q,hq,Lq,hQ,ht,hr⟩ := swap hs L hX
  cases h with
  | stay =>
    have hm := hp.mem_iff.mpr (show w ∈ E++[w] by simp)
    exact (clear L (by simp [show w ∈ D by simpa using hm])).elim
  | @step _ n _ _ U hn h =>
    have hw : w ∉ U := by
      have ht' : (w::(U++D)).Nodup := hp.symm.nodup (tail_nodup Lq)
      exact fun hm ↦ (List.nodup_cons.mp ht').1 (List.mem_append.mpr (Or.inl hm))
    have hj' : j ∉ U := fun hm ↦ clear Lq
      (hp.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ hm))))
    have hpath := (liftGuide L.top hQ hr hw hj' (z:=z)).follows h
    have no (hv : Path (Along q) w (w::D) n) : False := by
      have hh : ((w::D)++U).Perm (E++[w]) :=
        (List.Perm.cons w (List.perm_append_comm (l₁:=D) (l₂:=U))).trans hp
      exact noLoop hq Lq hh (by simp) (hv.join hpath)
    rcases hn with ⟨_,he⟩|⟨ht',he|⟨_,o,ho,he⟩⟩
    · exact (no (viaTip L.valid Lq.valid hb ht he)).elim
    · exact (no_next L.valid.1 (fun a ↦ (L.valid.2.2 a).1) L.top he).elim
    have hd : D = [] := by
      by_contra hd
      exact no (viaWrap Lq.valid hb ht hQ hd ho he)
    exact ⟨⟨_,by rw [hy,hd]⟩,ht'⟩

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
