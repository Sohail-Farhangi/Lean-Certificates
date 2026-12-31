module

public import PCoeff.SeaMargins
public import PCoeff.SeaCrest

/-! # No recovery through a blocked lower group -/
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

namespace Shoal
variable {W : List (Fin k)} {c₀ : ℝ}




theorem lower_entry (hw : W ≠ []) (hr : r - z j < 0)
    (hn : ∀ n ∈ W, ¬ Crest.edge p j n) :
    ¬ admits p z j l (j::W) r := by
  rintro ⟨V,hV,he⟩
  cases hV with
  | stay =>
    have hh := (perm_of he).length_eq
    simp at hh
  | @step j m j' r V ht hv =>
    rw [cons_vector j V,cons_vector j W] at he
    have hh := perm_of (add_left_cancel he)
    have hm : m ∈ V := by
      cases hv with
      | stay => exact (hw (by simpa using hh.symm)).elim
      | step => exact List.mem_cons_self
    exact hn m (hh.mem_iff.mp hm) (ht.resolve_left (fun h ↦ hr.not_ge h.1)).2

theorem lower_shut (hp : p.Valid) (h : Path (After p.bottom) i U j)
    (he : Path (After p.bottom) j (j::W) o) (hv : Path (After p.bottom) o V l)
    (hw : W ≠ []) (hn : ∀ n ∈ W, ¬ Crest.edge p j n)
    (ha : Under.below p z a U) (hb : Under.below p z a V) (hc : Under.post p z j < a) :
    ¬ admits p z i l (U++(j::W)++V) (-a-R p z i) := by
  intro hm
  rw [List.append_assoc] at hm
  have ht := Under.remove hp h ha hm
  rw [Under.post] at hc
  exact lower_entry hw (by linarith : -a-R p z j-z j < 0) hn (Under.peel hp he hv hb ht)

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
