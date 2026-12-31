module

public import PCoeff.SeaEdge
public import PCoeff.SeaLast

/-! # A forced terminal step may be deleted -/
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


theorem trim (hp : p.Valid) (h : Path (After p.top) i U j) (ha : After p.top j l)
    (hs : r - spanLen (U++[j]) z < 0) (hr : admits p z i l (U++[j]) r) :
    admits p z i j U r := by
  obtain ⟨V,hV,he⟩ := hr
  have hv := perm_of he
  obtain ⟨B,m,rfl,hB,hn⟩ := final_step hV (fun h' ↦ by
    have hg := hv.length_eq
    simp [h'] at hg)
  have hm := hv.mem_iff.mp (show m ∈ B++[m] by simp)
  have ht : r - spanLen B z - z m < 0 := by
    have hh : spanLen (B++[m]) z = spanLen (U++[j]) z := by
      rw [span_vector,span_vector,he]
    rw [← hh,spanLen_append] at hs
    simpa [spanLen,sub_sub] using hs
  have hn' : After p.top m l := by
    rcases hn with hh|⟨_,hh|⟨hh,_⟩⟩
    · exact (ht.not_ge hh.1).elim
    · exact hh
    exact (avoid hp (extend h ha) hm hh).elim
  have hj := same_prev hp hn' ha
  subst m
  rw [append_vector,append_vector] at he
  exact ⟨B,hB,add_right_cancel he⟩

end Sea
end Riding
end Defect
end PMix.Fixed
