module

public import PCoeff.FerryLocate

/-! # Locating every point in the later tower partition -/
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


namespace Ferry
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen


theorem placement (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀)
    (hu : u ∈ Ico 0 (x l)) :
    ∃ i B C v, itinerary J i = B++l::C ∧ v ∈ Ico 0 (a₀ i) ∧
      u = v+a₀ ⬝ᵥ anchor p r₀ J l i B := by
  have ha : L p x l+u ∈ piece p.top x l := cell_piece hu
  obtain ⟨i,N,hn,a,ha',he⟩ := h.reach hp hw
    (piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hw.positive l ha)
  let v := a-L r₀ a₀ i
  have hv : v ∈ Ico 0 (a₀ i) :=
    ⟨sub_nonneg.mpr ha'.1,sub_lt_iff_lt_add'.mpr ha'.2⟩
  have ha₀ : (p.iet x)^[N] a ∈ piece p.top x l := by rwa [he]
  have hh := piece_unique hw.positive ((h.tower hp hw ha').2 N hn) ha₀
    (hp.2.2 _).1 (hp.2.2 _).1
  have hc : itinerary J i = (itinerary J i).take N ++ l::(itinerary J i).drop (N+1) := by
    rw [← hh,← List.drop_eq_getElem_cons hn,List.take_append_drop]
  obtain ⟨hf,_⟩ := locate h hp hw hc hv
  have ht := ending hf
  rw [List.length_take,min_eq_left hn.le,show L r₀ a₀ i+v = a by unfold v; ring,he] at ht
  exact ⟨_,_,_,v,hc,hv,add_left_cancel ht⟩

end Ferry
end Riding
end Defect
end PMix.Fixed
