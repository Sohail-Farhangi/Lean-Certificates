module

public import PCoeff.PathFree
public import PCoeff.PathHorizontal

/-! # Matched horizontal translates remain first excursions -/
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


namespace PathCost
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


theorem shift (Z : Floor W p x z d P) (hd : 0 < d)
    (hx : Independent x) (hg : |p.jump x l| ≤ x l)
    (hf : Keel.Facing β (L p x l) (R p x l))
    (_hu : u ∈ Ico 0 (x l)) (hy : y ∈ Ico 0 (height p z l))
    (hj : j ≠ l) (hv : v ∈ Ico 0 (x j)) (hb : b ∈ Ico 0 (height p z j))
    (ht : 0 ≤ t) (he : W.V.move t (P (L p x l+u) y) = P (L p x j+v) b)
    (hc : Count x l β l j (v-u) 0)
    (hs : |s| ≤ x l) (ha : Against β s) (hw : u+s ∈ Ico 0 (x l))
    (hq : W.V.move t (P (L p x l+(u+s)) y) =
      W.H.move s (W.V.move t (P (L p x l+u) y))) :
    Jet.Clear W P p x l y t 0 (u+s) := by
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨l,Finset.mem_univ l⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y+t)/height p z o)
  have hn' := (div_lt_iff₀ (Z.high o)).mp hn
  obtain ⟨j',v',b',_,hv',hb',he',_⟩ :=
    PathCost.flight Z hg hf (fun a ↦ ho a (Finset.mem_univ a)) hw hy ht hn'
  rw [he] at hq
  have hh := horizontal Z hd hv hv' hb hb' (hq.symm.trans he') hj hs ha
  refine free Z hx hg hf hw hy hv' hb' he' ?_
  simpa only [add_zero,show v-u+(v'-(v+s)) = v'-(u+s) by ring] using hc.join hh

end PathCost
end Riding
end Defect
end PMix.Fixed
