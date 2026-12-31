module

public import PCoeff.SeaIsolate

/-! # Splitting the vertical section at an arbitrary upper corner -/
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

namespace Crest


theorem low.cons (hi : r < z i) (ht : low z (r-z i) V) : low z r (i::V) := by
  intro W j B he
  cases W with
  | nil =>
    have ha := (List.cons.inj he).1
    subst j
    simpa [spanLen] using hi
  | cons o W =>
    obtain ⟨rfl,hb⟩ := List.cons.inj he
    simpa [spanLen,add_comm] using sub_lt_iff_lt_add.mp (ht W j B hb)

theorem gap (hp : p.Valid) (hs : Solitary p)
    (h : Path (edge p) i U j) (he : edge p j o)
    (hv : Path (edge p) o V l) (hd : avoids p (j::V))
    (ht : ∀ a, 0 ≤ a → a < b → reaches p z i l (U++j::V) (a-L p z i))
    (hU : ∀ a < b, low z (a-L p z i) U)
    (hV : ∀ a < b, low z (a-L p z i-spanLen (U++[j]) z) V)
    (hc : c = L p z i+spanLen (U++[j]) z) (hj : 0 ≤ c) (hj' : c ≤ b) :
    min c (b-c) ≤ split p z i l (U++j::V) := by
  have hh : Path (edge p) i (U++j::V) l := h.join (.step he hv)
  apply min_le_min
  · have hm : c-0 ≤ volume.real (openLine p z i l (U++j::V)) := by
      refine base_estimate (p:=p) (z:=z) (i:=i) (j:=l) (U:=U++j::V) (fun _ h ↦ h.1) ?_
      rintro a ⟨ha,hb⟩
      have hjb := hb.trans_le hj'
      refine ⟨ht a ha hjb,clear hh ((hU a hjb).glue (low.cons ?_ ?_))⟩
      · rw [spanLen_append,show spanLen [j] z = z j by simp [spanLen]] at hc
        linarith
      have hm' := hV a hjb
      rwa [spanLen_append,show spanLen [j] z = z j by simp [spanLen],← sub_sub] at hm'
    rwa [sub_zero] at hm
  refine base_estimate (p:=p) (z:=z) (i:=i) (j:=l) (U:=U++j::V) (fun _ h ↦ h.1) ?_
  rintro a ⟨ha,hb⟩
  exact ⟨ht a (hj.trans ha) hb,isolated hp hs h he hv hd (hU a hb) (hV a hb) (by linarith)⟩

end Crest

end Sea
end Riding
end Defect
end PMix.Fixed
