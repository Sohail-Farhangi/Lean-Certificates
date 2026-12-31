module

public import PCoeff.GullyStand
public import PCoeff.GullyAdvance

/-! # Recognizing a low block from a prefix on the other row -/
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

open Prism.Hinge.Strand.Basin.Moor.Loch.Point Cove
namespace Gully
variable {S Z : Finset (Fin k)} {τ : ℝ} {D₁ D₂ : List (Fin k)}


theorem recognize (hr : W = B₁++(i::B)++[l]) (hn : W.Nodup)
    (ht : ∃ n ∈ B, n ∈ S) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (he : ∀ n ∈ B++[l], τ ≤ position W z n)
    (hv : ∀ m ∈ B, m ∈ S → |z m| ≤ c ∧ position W z m ≤ c)
    (hs : Stand B S z c) : Dip B S z (position W z i + z i) (2*c) c τ := by
  have hB : B.Nodup := by
    rw [hr] at hn
    exact (List.nodup_cons.mp (List.nodup_append'.mp (List.nodup_append'.mp hn).1).2.1).2
  refine ⟨ht,?_,?_,fun _ _ _ hh hu ↦ hs.apart hB hc (fun m hm hm' ↦ (hv m hm hm').1) hh hu,
    by linarith,hτ⟩
  · intro U V hu
    obtain ⟨j,V',hh⟩ := endpoint (l:=l) hu
    rw [advance hr hn hh]
    exact he _ (by rw [hh]; simp)
  intro U m V hu hm
  rw [advance hr hn (U:=U) (j:=m) (V:=V++[l]) (by simp [hu])]
  exact (hv _ (by simp [hu]) hm).2

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
