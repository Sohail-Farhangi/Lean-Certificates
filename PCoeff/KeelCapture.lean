module

public import PCoeff.KeelFlight

/-! # A nonzero integral coefficient forces a visit on every successful comparison -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem required (Z : Floor W p x z d P) (hd : 0 < d)
    (hx : Independent x) (hf : Grid f) (hf' : x ⬝ᵥ f = s) (hl : f l ≠ 0)
    (hg : |p.jump x l| ≤ x l) (hs : |s| ≤ x l) (ht : 0 ≤ t)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (he : W.H.move s (P (L p x i+u) y) = W.V.move t (P (L p x i+u) y))
    (ha : Avoid W P p x z l t (P (L p x i+u) y)) : False := by
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (height p z) ⟨i,Finset.mem_univ i⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y+t)/height p z o)
  obtain ⟨j,v,b,hj,hv,hb,hm,he'⟩ := flight Z hg (fun a ↦ ho a (Finset.mem_univ a))
    hu hy ht ((div_lt_iff₀ (Z.high o)).mp hn) ha
  have hh := horizontal Z hd hu hv hy hb (he.trans he') (Avoid.other ht hu hy ha) hj hs
  have hr := hh.add hm
  rw [show u+s-v+(v-u) = s by ring] at hr
  exact hl (hr.entry hx hf hf')

theorem capture (Z : Floor W p x z d P) (hd : 0 < d)
    (hx : Independent x) (hf : Grid f) (hf' : x ⬝ᵥ f = s) (hl : f l ≠ 0)
    (hg : |p.jump x l| + |s| ≤ x l) (hs : 0 < |s|) (ht : 0 ≤ t)
    (hb : t ≤ N * height p z l) {n : ℕ} (hn : |p.jump x l| + N*|p.jump x l| ≤ n*|s|)
    (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (he : P (L p x i+u) y ∈ miss W (p.jump x l) (height p z l)) :
    P (L p x i+u) y ∈ miss W s t ∪ Beam.net W s (p.jump x l) (height p z l) n N := by
  by_cases h : W.H.move s (P (L p x i+u) y) = W.V.move t (P (L p x i+u) y)
  · right
    apply Beam.timely Z hs hg hn
    refine ⟨?_,he⟩
    by_contra hh
    exact required Z hd hx hf hf' hl ((le_add_of_nonneg_right hs.le).trans hg)
      ((le_add_of_nonneg_left (abs_nonneg _)).trans hg) ht hu hy h (avoid_of_late hb hh)
  exact Or.inl h

end Keel
end Riding
end Defect
end PMix.Fixed
