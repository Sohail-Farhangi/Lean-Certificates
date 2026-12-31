module

public import PCoeff.CordResort
public import PCoeff.PrismMirror

/-! # Keeping the other edges of the loop fixed -/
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


structure Holds (p q : Rows (Fin k)) (U : List (Fin k)) : Prop where
  top : ∀ a ∈ U, ∀ b, After p.top a b → After q.top a b
  bot : ∀ a ∈ U, ∀ b, After p.bottom a b → After q.bottom a b

theorem Holds.mixed (H : Holds p q U) (a) (ha : a ∈ U) (b) :
    Along p a b → Along q a b :=
  fun h ↦ h.imp (H.top a ha b) (H.bot a ha b)

theorem splice (hs : Solitary p) (L : End p w B C)
    (hc : ((j::D)++m::(U++[i])).Perm C) (hd : Path (After p.bottom) j (j::D) m)
    (ha : After p.top i j) (he : After p.top m o) :
    ∃ q F, Solitary q ∧ End q w B F ∧ ((i::D)++m::j::U).Perm F ∧ Holds p q U ∧
      Path (After q.bottom) i (i::D) m ∧ After q.top m j ∧ After q.top j o := by
  have h := resort hc
  have hn := h.symm.nodup (tail_nodup L)
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at hn
  have ht a := h.mem_iff (a:=a)
  simp only [List.mem_cons,List.mem_append] at ht
  have hi : i ∈ C := (ht i).mp (by simp)
  have hj : j ∈ C := (ht j).mp (by simp)
  have hm : m ∈ C := (ht m).mp (by simp)
  have hx : ∀ a ∈ j::D, a ∈ C ∧ a ≠ i := by
    intro a ha'
    rcases List.mem_cons.mp ha' with rfl|ha'
    · exact ⟨hj,(Ne.symm hn.1.1)⟩
    exact ⟨(ht a).mp (by simp [ha']),fun h' ↦ hn.1.2.2.1 (h' ▸ ha')⟩
  obtain ⟨q,F,hr,Lq,hf,H,hd',hh⟩ :=
    replace L hi hj hm hx (Ne.symm hn.1.2.1) (Ne.symm hn.2.1.1) ha hd he
  have hy (a) (ha' : a ∈ U) : a ≠ i ∧ a ≠ j ∧ a ≠ m ∧ a ≠ w :=
    ⟨fun h' ↦ hn.1.2.2.2 (h' ▸ ha'),fun h' ↦ hn.2.1.2.2 (h' ▸ ha'),
      fun h' ↦ hn.2.2.1.2 (h' ▸ ha'),distinct L ((ht a).mp (by simp [ha']))⟩
  refine ⟨q,F,hs.forward hr,Lq,(resort' h).trans hf.symm,⟨?_,?_⟩,hd',hh⟩
  · intro a ha' b
    obtain ⟨a₁,a₂,a₃,a₄⟩ := hy a ha'
    exact H.upper _ _ a₁ a₂ a₃ a₄
  intro a ha' b
  obtain ⟨a₁,a₂,a₃,a₄⟩ := hy a ha'
  exact H.lower _ _ a₁ a₂ a₃ a₄

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
