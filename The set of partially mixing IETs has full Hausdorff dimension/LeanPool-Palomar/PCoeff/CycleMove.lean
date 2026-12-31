module

public import PCoeff.CycleLive

/-! # Two explicit inverse moves at the ends of a block -/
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

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

namespace Cycle
open Wheel
variable {P Q J : List (Fin k)}


theorem Live.reverse (h : Live S q z) (hn : S.Nonempty)
    (he : Step p e q) (hs : e.side = side z) :
    Live S p (e.matrix ℝ *ᵥ z) := by
  obtain ⟨r,f,hf,hs',hr⟩ := h.next hn
  obtain ⟨rfl,rfl⟩ := predecessor he hf (hs.trans hs'.symm)
  exact hr

theorem no_repeat (h : (A ++ i::j::B).Nodup) :
    i ≠ j ∧ i ∉ A ∧ i ∉ B := by
  have ht := (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
  simp only [List.mem_cons,not_or] at ht
  exact ⟨ht.1,fun hm ↦ h.disjoint hm List.mem_cons_self,ht.2⟩

theorem Live.bottom (h : Live S q z) (hn : S.Nonempty) (ha : q.top = A++i::j::C)
    (hb : q.bottom = B++[w,i]) (hs : 0 < ∑ m, z m) :
    ∃ v, Live S ⟨A++i::(C++[j]),B++[w,i]⟩ v ∧
      v i = z i + z j ∧ (∀ o, o ≠ i → v o = z o) ∧
      (∑ m, v m) = (∑ m, z m) + z j := by
  have hu := h.1.data.1.1
  rw [ha] at hu
  obtain ⟨hne,h₁,h₂⟩ := no_repeat hu
  let e : Arrow (Fin k) := ⟨.bottom,i,j⟩
  have he : Step ⟨A++i::(C++[j]),B++[w,i]⟩ e q := by
    refine ⟨hne,B++[w],A,C,h₁,h₂,?_,?_⟩
    · simp [e,orient]
    cases q
    simp_all [e,orient]
  exact ⟨_,h.reverse hn he (by simp [e,side,hs]),e.mul_winner z,
    fun _ ho ↦ e.mul_other _ ho,gain_sum e z⟩

theorem Live.top (h : Live S q z) (hn : S.Nonempty) (ha : q.top = A++[w])
    (hb : q.bottom = B++[w,i]) (hs : (∑ m, z m) < 0) :
    ∃ v, Live S q v ∧ v w = z w + z i ∧ (∀ o, o ≠ w → v o = z o) ∧
      (∑ m, v m) = (∑ m, z m) + z i := by
  have hu := h.1.data.1.2.1
  rw [hb] at hu
  obtain ⟨hne,h₁,h₂⟩ := no_repeat hu
  let e : Arrow (Fin k) := ⟨.top,w,i⟩
  have he : Step q e q := by
    refine ⟨hne,A,B,[],h₁,h₂,?_,?_⟩ <;> cases q <;> simp_all [e,orient]
  exact ⟨_,h.reverse hn he (by simp [e,side,hs.not_gt]),e.mul_winner z,
    fun _ ho ↦ e.mul_other _ ho,gain_sum e z⟩

end Cycle

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
