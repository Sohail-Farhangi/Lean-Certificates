module

public import PCoeff.CoveAlternative

/-! # Horizontal margin and a barrier along a lifted upper path -/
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


structure Wide (x : Fin k → ℝ) (s u τ : ℝ) (i l : Fin k) (B : List (Fin k)) : Prop where
  left : |s| ≤ x i
  right : |s| ≤ x l
  width : spanLen B x ∈ Icc 0 |s|
  price : u < (|s|-spanLen B x)*τ

theorem Wide.paid (hw : Wide x s u τ i l B) (hc : τ ≤ c)
    (hp : (|s| - spanLen B x) * min c (c+τ-c) ≤ u) : False := by
  rw [add_sub_cancel_left,min_eq_right hc] at hp
  exact hw.price.not_ge hp

theorem wrap (hp : p.Valid) (hs : Solitary p) (hf : Uniform p x z s u)
    (hw : Wide x s u τ i l B) (h : Path (Crest.edge p) i (i::B) l)
    (hd : Crest.avoids p (i::B)) (hlen : (i::B).length ≤ 2*k)
    (ht : ∀ a, 0 ≤ a → a < b → reaches p z i l (i::B) (a-L p z i))
    (hτ : 0 ≤ τ) (hz : Apart z τ) (hh : Clear z τ (L p z i) b (i::B)) :
    High z (L p z i) b (i::B) := by
  rcases hh.alternative hz (List.cons_ne_nil _ _) hlen with h'|⟨U,j,V,c,he,hc,hc',hb,hU,hV⟩
  · exact h'
  rw [he] at hd h ht
  obtain ⟨h',o,ho,h''⟩ := cut h
  refine (hw.paid hc' (Crest.price hp hs hf h' ho h''
    (fun m hm ↦ hd m (List.mem_append_right _ hm)) (fun a ha ha' ↦ ht a ha (ha'.trans_le hb))
    (fun _ ha ↦ hU.low ha) ?_ hc (hτ.trans hc') (le_add_of_nonneg_right hτ)
    he.symm hw.width hw.left hw.right)).elim
  intro a ha
  rw [sub_sub,← hc]
  exact hV.low ha

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
