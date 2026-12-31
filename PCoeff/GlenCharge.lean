module

public import PCoeff.GlenBudget
public import PCoeff.GlenSplit

/-! # Cross-column toll for an arbitrary connecting band -/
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


namespace Glen
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


def Band (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k)
    (r : Rows (Fin k)) (Y : Fin k → ℝ) (i : Fin k) (F : Set ℝ) :=
  MeasurableSet F ∧ F ⊆ Fresh (Y i) (r.jump Y i) ∧
    ∃ U : List (Fin k), l ∈ U ∧ ∀ v ∈ F, ∃ a, follows p x U a (L r Y i+v)

def levy (K : ℝ) (N : ℕ) (u g A : ℝ) := 32*K*↑(N*N:ℕ)*u*|g|/A

theorem charge [StandardBorelSpace X] (Z : Floor W p x z d P) (hd : 0 < d)
    (hA : Calibrated Z hm K) (hK : 0 ≤ K) (hs : Simple p) (hx : Independent x)
    (hi : Terminal p.top l ∨ Terminal p.bottom l)
    (hk : k < N) (he : 0 < |s|) (hg : 0 < |p.jump x l|) (hl : |p.jump x l| ≤ N*|s|)
    (hw : 4*|p.jump x l| ≤ x l) (hb : 4*(need N*|s|) ≤ x l)
    (h : Walk p M₀ r₀) (hw' : Widths M₀ x a₀) (hi' : l ∉ itinerary M₀ i)
    (hg' : 0 < |r₀.jump a₀ i|) (hb' : 8*|r₀.jump a₀ i| ≤ a₀ i)
    (he' : 8*((N+1)*|s|) ≤ a₀ i)
    (hu : error W s t ≤ u) (hF : Band p x l r₀ a₀ i F) :
    volume.real F ≤ levy K N u (p.jump x l) (x l*height p z l) +
      levy K N u (r₀.jump a₀ i) (a₀ i*height r₀ (undo M₀ z) i) := by
  obtain ⟨G,hG,hfin,hmG,A,_,hmA,ht⟩ := pay Z hd hA hK hs hx hi hk he hg hl hw hb t
  obtain ⟨hF,h₁,U,hU,h₂⟩ := hF
  obtain ⟨E,hE,hE',h₃,h₄⟩ := split Z.valid Z.widths hU hG hfin hF
    (b:=a₀ i) (fun _ hv ↦ (h₁ hv).1) h₂
  have h₅ := budget Z hA hd hK h hw' hi' (by positivity) ht hg' hb' he'
    hE (hE'.trans h₁) h₄
  refine h₃.trans (add_le_add ?_ ?_)
  · rw [levy,le_div_iff₀ (mul_pos (Z.widths l) (Z.high l)),mul_comm]
    refine hmG.trans ?_
    have hu' : 0 ≤ error W s t := measureReal_nonneg
    gcongr
    norm_num
  have hh : 0 < height r₀ (undo M₀ z) i := by
    rw [← Traverse.cost_label h Z.valid]
    apply lt_of_le_of_ne (Edge.cost_nn Z.high _)
    intro he
    have ha := itinerary_pos M₀ i
    rw [Edge.cost_zero Z.high he.symm] at ha
    exact (lt_irrefl 0 ha)
  rw [levy,le_div_iff₀ (mul_pos (by linarith only [hb',hg']) hh),mul_comm]
  refine h₅.trans ?_
  have ha : μ.real A ≤ 4*↑(N*N:ℕ)*u := hmA.trans (by gcongr)
  calc
    _ ≤ 8*K*(4*↑(N*N:ℕ)*u)*|r₀.jump a₀ i| := by gcongr
    _ = _ := by ring

end Glen
end Riding
end Defect
end PMix.Fixed
