module

public import PCoeff.CordTerminal

/-! # Replacing an additional-letter wrap by a direct upper path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}

open Defect.Riding Defect.Riding.Ports


open Defect PMix.Zip

theorem wrapped (hs : Solitary p) (T : End p w B C) (hj : j ∈ C)
    (h : Barrier.route p z w w [j] a) :
    Terminal p.bottom j ∧ ∃ V, Sail p z j (a - L p z j) V w ∧ vector V = left p w - left p j := by
  obtain ⟨_,U,hU,he⟩ := h
  rw [profile,sub_self,sub_zero,vector_one] at he
  rw [cost_one] at hU
  obtain ⟨hb,hv⟩ := terminal hs T hj hU he
  refine ⟨hb,?_⟩
  have ht : L p z w+z w = ∑ i, z i :=
    (show Terminal p.top w from T.top).total T.valid.1 (fun i ↦ (T.valid.2.2 i).1) z
  have hb' : R p z j+z j = ∑ i, z i := hb.total T.valid.2.1 (fun i ↦ (T.valid.2.2 i).2) z
  have hv' : a - L p z j - z j = a - height p z j - L p z w - z w := by
    rw [height_roof,roof]
    linarith only [ht,hb']
  have hx := full_cycle T.valid T.top hb he
  cases hU with
  | stay =>
    obtain ⟨X,E,hX⟩ := topPrefix T.valid T.top (distinct T hj)
    have hh : vector ([] : List (Fin k)) = point w + vector E := by
      rw [hx,← sub_sub,prefixDiff T.valid hX,cons_vector j E,vector_one]
      change _ + (_ + _ - point j) = _
      abel
    have hh' := congrFun hh w
    simp only [show vector ([] : List (Fin k)) = 0 by ext; simp [vector,Rauzy.visits],
      Pi.zero_apply,Pi.add_apply,point,Pi.single_eq_same] at hh'
    have hn := counts_nn E w
    linarith
  | @step _ n _ _ U hn hU =>
    obtain ⟨ha,hvU⟩ := after_wrap T.valid T.top hb hn hv he
    refine ⟨j::U,.step (.inr ⟨hv'.trans_lt hv,.inl ha⟩) (hv'.symm ▸ hU),?_⟩
    rw [cons_vector,vector_one,hvU,show left p n = left p j + point j from step_row ha]
    change point j + _ = _
    abel

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
