module

public import PCoeff.CordMiddle

/-! # Splicing adjacent segments of a mixed cycle -/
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


theorem clear (L : End p w B C) : w ∉ C := by
  have hh := L.valid.2.1
  rw [L.bottom] at hh
  exact (List.nodup_cons.mp (List.nodup_append'.mp hh).2.1).1

theorem distinct (L : End p w B C) (hm : m ∈ C) : m ≠ w :=
  fun he ↦ clear L (he ▸ hm)

structure Slide (p q : Rows (Fin k)) (i j m w : Fin k) : Prop where
  upper : ∀ a b, a ≠ i → a ≠ j → a ≠ m → a ≠ w → After p.top a b → After q.top a b
  lower : ∀ a b, a ≠ i → a ≠ j → a ≠ m → a ≠ w → After p.bottom a b → After q.bottom a b

theorem Slide.along (H : Slide p q i j m w)
    (ha : g ≠ i) (hb : g ≠ j) (hc : g ≠ m) (hd : g ≠ w) (he : Along p g h) :
    Along q g h :=
  he.imp (H.upper _ _ ha hb hc hd) (H.lower _ _ ha hb hc hd)

theorem replace (L : End p w B C) (hi : i ∈ C) (hj : j ∈ C) (hm : m ∈ C)
    (hD : ∀ a ∈ j::D, a ∈ C ∧ a ≠ i) (h₁ : m ≠ i) (h₂ : m ≠ j)
    (ha : After p.top i j) (hd : Path (After p.bottom) j (j::D) m) (he : After p.top m o) :
    ∃ q F, Reach p q ∧ End q w B F ∧ F.Perm C ∧ Slide p q i j m w ∧
      Path (After q.bottom) i (i::D) m ∧ After q.top m j ∧ After q.top j o := by
  obtain ⟨p₁,F,hr,L₁,hF,ht,hb⟩ := pivot L hi
  have ht₁ : Terminal p₁.bottom i := ⟨B++[w]++F,by simp [L₁.bottom]⟩
  obtain ⟨p₂,h₂r,⟨A,hA⟩,h₂b,h₂t⟩ :=
    pop L₁.valid L₁.top ht₁ (ht.symm ▸ ha) (distinct L hj)
  have ht₂ : Terminal p₂.top j := ⟨A++[w],by simp [hA]⟩
  have hd' : Path (After p₁.bottom) j (j::D) m := by
    refine hd.change ?_
    intro a haa b he'
    exact hb a b (distinct L (hD a haa).1) (hD a haa).2 he'
  obtain ⟨p₃,G,h₃r,h₃t,h₃b,h₃,hG,h₃k,hd₃⟩ :=
    middle (h₂r.valid L₁.valid) ht₂ (h₂b.trans L₁.bottom)
      ⟨F,rfl⟩ (hF.mem_iff.mpr hj) h₁ (h₂b.symm ▸ hd')
  have he' : After p₃.top m o := h₃t.symm ▸ h₂t m o h₁ h₂ (ht.symm ▸ he)
  obtain ⟨q,h₄r,h₄t,h₄b,h₄k,hmj,hjo⟩ :=
    put (h₃r.valid (h₂r.valid L₁.valid)) (h₃t.trans hA) h₃ (distinct L hm) h₂ he'
  have hq := chain hr (chain h₂r (chain h₃r h₄r))
  refine ⟨q,G,hq,⟨hq.valid L.valid,h₄t,h₄b.trans h₃b⟩,hG.trans hF,⟨?_,?_⟩,
    h₄b.symm ▸ hd₃,hmj,hjo⟩
  · intro a b ai aj am aw h
    exact h₄k a b am aw (h₃t.symm ▸ h₂t a b ai aj (ht.symm ▸ h))
  intro a b ai aj am aw h
  exact h₄b.symm ▸ h₃k a b aj am (h₂b.symm ▸ hb a b aw ai h)

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
