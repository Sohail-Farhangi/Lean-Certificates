module

public import PCoeff.WindIncompatible

/-! # A single exceptional set for all first excursions to other columns -/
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


namespace Windward
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}


def Link (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (β : Bool) (s : ℝ) (N : ℕ) (q q' : X) :=
  ∃ j u y v b r, room (x l) (need N*|s|) u ∧ y ∈ Ico 0 (height p z l) ∧
    q = P (L p x l+u) y ∧ l ≠ j ∧ room (x j) ((N+1)*|s|) v ∧ b ∈ Ico 0 (height p z j) ∧
    q' = P (L p x j+v) b ∧ 0 ≤ r ∧ W.V.move r q = q' ∧ PathCost.Count x l β l j (v-u) 0

omit [IsFiniteMeasure μ] in
theorem cover_links (Z : Floor W p x z d P) (hd : 0 < d)
    (hs : Simple p) (hx : Independent x) (hi : Terminal p.top l ∨ Terminal p.bottom l)
    (hk : k < N) (he : 0 < |s|) (hg : 0 < |p.jump x l|) (hl : |p.jump x l| ≤ N*|s|)
    (hw : |p.jump x l| ≤ x l) (hf : Keel.Facing β (L p x l) (R p x l)) (t : ℝ) :
    ∃ A : Set X, MeasurableSet A ∧ μ.real A ≤ 4*(N*N:ℕ)*error W s t ∧
      ∀ q q', Link W P p x z l β s N q q' → q ∈ A ∨ q' ∈ A := by
  obtain ⟨n,hn,hb,hm⟩ := select (by omega : 0 < N) he hg hl hf
  refine ⟨_,measurable_stain W s t (-(n:ℝ)*height p z l) (N*N),stain_le ..,?_⟩
  rintro _ _ ⟨j,u,y,v,b,r,hu,hy,rfl,hj,hv,hb',rfl,hr,hr',hc⟩
  by_contra! h
  have hv' := hv.mem (by positivity)
  have ha := (hv.shift (a:=-(n:ℝ)*p.jump x l) (e':=0)
    (by rw [add_zero,neg_mul,abs_neg]; exact hb)).mem le_rfl
  apply sweep Z hd hx hk hw hf hm hu hy hr ⟨j,v,b,hv',hb',hr',hc⟩ h.1
    (by rw [hr']; exact h.2)
  rw [hr']
  exact incompatible Z hs hx hi hn hj hv' ha hb'

end Windward
end Riding
end Defect
end PMix.Fixed
