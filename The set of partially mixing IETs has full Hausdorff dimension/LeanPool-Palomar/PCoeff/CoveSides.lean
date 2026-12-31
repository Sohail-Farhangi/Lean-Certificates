module

public import PCoeff.CoveRead
public import PCoeff.CoveWrap

/-! # Ordinary upper and lower paths, with separated posts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed







namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}


theorem upper (hp : p.Valid) (hs : Solitary p) (hf : Uniform p x z s u)
    (hw : Wide x s u τ i l B) (h : Path (After p.top) i (i::B) l)
    (hlen : (i::B).length ≤ 2*k) (hi : b ≤ height p z i) (hl : b ≤ height p z l)
    (hτ : 0 ≤ τ) (hz : Apart z τ) (hh : Clear z τ (L p z i) b (i::B)) :
    High z (L p z i) b (i::B) := by
  rcases hh.alternative hz (List.cons_ne_nil _ _) hlen with h'|⟨U,j,V,c,he,hc,hc',hb,hU,hV⟩
  · exact h'
  rw [he] at h
  obtain ⟨h',o,ho,h''⟩ := cut h
  have he' : L p z j = L p z i + spanLen U z := h'.distance z
  have ho' : L p z o = L p z j + z j := ho z
  rw [spanLen_append,show spanLen [j] z = z j by simp [spanLen]] at hc
  have hm : post p z j = c := by rw [post]; linarith
  have hv : High z (L p z o) (c+τ) V := by
    rwa [show (L p z o) = c by linarith]
  have hg := top_price hp hs hf h' ho h'' (hb.trans hi) (hb.trans hl)
    (hU.upper h') (hv.upper h'') ((hτ.trans hc').trans hm.ge)
    (hm.trans_le (le_add_of_nonneg_right hτ)) he.symm hw.width hw.left hw.right
  rw [hm] at hg
  exact (hw.paid hc' hg).elim

theorem lower (hp : p.Valid) (hs : Solitary p) (hf : Uniform p x z s u)
    (hw : Wide x s u τ i l B) (h : Path (After p.bottom) i (i::B) l)
    (hlen : (i::B).length ≤ 2*k) (hi : b ≤ height p z i) (hl : b ≤ height p z l)
    (hτ : 0 ≤ τ) (hz : Apart z τ) (hh : Clear (-z) τ (-R p z i) b (i::B)) :
    High (-z) (-R p z i) b (i::B) := by
  rcases hh.alternative hz.neg (List.cons_ne_nil _ _) hlen with h'|⟨U,j,V,c,he,hc,hc',hb,hU,hV⟩
  · exact h'
  rw [he] at h
  obtain ⟨h',o,ho,h''⟩ := cut h
  have he' : R p z j = R p z i + spanLen U z := h'.distance z
  have ho' : R p z o = R p z j + z j := ho z
  rw [span_negative,spanLen_append,show spanLen [j] z = z j by simp [spanLen]] at hc
  have hm : Under.post p z j = c := by rw [Under.post]; linarith
  have hv : High (-z) (-R p z o) (c+τ) V := by
    rwa [show (-R p z o) = c by linarith]
  have hg := bottom_price hp hs hf h' ho h'' (hb.trans hi) (hb.trans hl)
    (hU.lower h') (hv.lower h'') ((hτ.trans hc').trans hm.ge)
    (hm.trans_le (le_add_of_nonneg_right hτ)) he.symm hw.width hw.left hw.right
  rw [hm] at hg
  exact (hw.paid hc' hg).elim

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
