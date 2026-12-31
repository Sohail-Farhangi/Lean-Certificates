module

public import PCoeff.RidingBounded
public import PCoeff.RidingUnique

/-! # Exact test for a horizontal passage -/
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


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem realize (Z : Floor W p x z d P)
    (hd : 0 < d) (hs : 0 ≤ ∑ i, z i) (hr : Here p z i r) (hu : u ∈ Ico 0 (x i))
    (ha : 0 ≤ a) :
    ∃ U j v, Sail p z i r U j ∧ v ∈ Ico 0 (x j) ∧ u+a = spanLen U x + v := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ x ⟨i,Finset.mem_univ i⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((u+a)/x j)
  exact sail_bounded Z.toChart Z.valid hd hs (Z.widths j) (fun l ↦ hj l (Finset.mem_univ _))
    hr (add_nonneg hu.1 ha) ((div_lt_iff₀ (Z.widths j)).mp hn)

theorem passage (Z : Floor W p x z d P)
    (hd : 0 < d) (hs : 0 ≤ ∑ i, z i) (ha : 0 ≤ a)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hr : Here p z i r) (ht : Here p z j t) :
    W.H.move a (cell P p x z i u r) = cell P p x z j v t ↔
      ∃ U, Sail p z i r U j ∧ u+a = spanLen U x + v ∧ r-spanLen U z = t := by
  constructor
  · intro he
    obtain ⟨U,o,b,hU,hb,hf⟩ := realize Z hd hs hr hu ha
    obtain ⟨hn,hg⟩ := hU.travel Z.toChart Z.valid hd Z.widths hr hu hb hf
    obtain ⟨rfl,rfl,ht'⟩ := unique Z hb hv hn ht (hg.symm.trans he)
    exact ⟨U,hU,hf,ht'⟩
  rintro ⟨U,hU,hf,rfl⟩
  exact (hU.travel Z.toChart Z.valid hd Z.widths hr hu hv hf).2

end Riding

end Defect

end PMix.Fixed
