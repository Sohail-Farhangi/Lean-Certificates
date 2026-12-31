module

public import PCoeff.Spelling

/-! # An unbordered delimiter makes gaps suffix-free in reverse -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}


open PMix.Marker

theorem clean_overlap {α : Type*} {P w t v : List α} (hc : Clean P)
    (h : P++w = t++P++v) (hn : t ≠ []) :
    ∃ u, t = P++u ∧ w = u++P++v := by
  obtain ⟨d,hd,_⟩ := cancel_long h.symm (by rw [List.length_append]; omega)
  obtain ⟨u,hu⟩ := hc t d hn hd
  refine ⟨u,hu,?_⟩
  apply List.append_cancel_left (as:=P)
  rw [hu] at h
  simpa only [List.append_assoc] using h

theorem unique_gap (hA : Walk r A r) (hJ : Walk r J r) (hc : Clean (A++J))
    {i j : Gaps r A J} {t : List (Arrow (Fin k))} (ht : Walk r t r)
    (he : A ++ Rauzy.segment A J j.val = t ++ (A ++ Rauzy.segment A J i.val)) :
    i = j := by
  have hu : (A++J)++j.val = t++(A++J)++i.val := by
    apply List.append_cancel_right (bs:=A)
    simpa only [Rauzy.segment,List.append_assoc] using he
  by_cases hn : t = []
  · rw [hn,List.nil_append] at hu
    exact Subtype.ext (List.append_cancel_left hu).symm
  obtain ⟨u,ht',hj⟩ := clean_overlap hc hu hn
  rw [ht'] at ht hn
  have hw := (hA.append hJ).after ht
  have hl := j.property.2 u hw (i.val++A++J) (by simp only [marked,Rauzy.segment,hj,
    List.append_assoc])
  rw [hj,List.length_append,List.length_append] at hl
  have hm : (A++J++u).length ≠ 0 := fun hh ↦ hn (List.length_eq_zero_iff.mp hh)
  rw [List.length_append] at hm
  have hc' : A ++ J = [] := List.length_eq_zero_iff.mp (by omega)
  have hi := j.property.2 [] (.nil _) (j.val++A++J) (by
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hc'
    simp [marked,Rauzy.segment])
  rw [hj,List.length_append,List.length_append,List.length_nil] at hi
  omega

end Return

end PMix.Fixed
