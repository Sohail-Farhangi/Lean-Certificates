module

public import PCoeff.PathFlight

/-! # Counting between specified endpoints at any nonnegative time -/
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


theorem count (Z : Floor W p x z d P) (hg : |p.jump x l| ≤ x l)
    (hd : Keel.Facing β (L p x l) (R p x l))
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (hv : v ∈ Ico 0 (x j)) (hb : b ∈ Ico 0 (height p z j)) (ht : 0 ≤ t)
    (he : W.V.move t (P (L p x i+u) y) = P (L p x j+v) b) :
    ∃ c, 0 ≤ c ∧ Count x l β i j (v-u) c ∧
      (c = 0 → j = l → i = l ∧ ∃ n : ℕ, v-u = n*p.jump x l) := by
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨i,Finset.mem_univ i⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y+t)/height p z o)
  have hn' := (div_lt_iff₀ (Z.high o)).mp hn
  obtain ⟨j',v',b',c,hv',hb',he',hc,hh,hr⟩ :=
    PathCost.flight Z hg hd (fun a ↦ ho a (Finset.mem_univ a)) hu hy ht hn'
  have ht' : Here p z j (b-L p z j) := by rw [Here,add_sub_cancel,← height_roof]; exact hb
  have ht'' : Here p z j' (b'-L p z j') := by rw [Here,add_sub_cancel,← height_roof]; exact hb'
  obtain ⟨hj,hv₁,_⟩ := Riding.unique Z hv hv' ht' ht''
    (by simpa only [cell,add_sub_cancel] using he.symm.trans he')
  subst j' v'
  exact ⟨c,hc,hh,hr⟩

end PathCost
end Riding
end Defect
end PMix.Fixed
