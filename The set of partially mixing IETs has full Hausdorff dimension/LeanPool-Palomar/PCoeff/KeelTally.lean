module

public import PCoeff.KeelMarked

/-! # A closed visit with zero intersection is a pure power -/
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

open Prism.Shape Traverse.Region
variable {β : Bool} {A₀ B₀ w₀ : ℝ}


theorem tally (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hd : Facing β (L p x l) (R p x l)) (h : follows p x V a b) :
    mark β (L p x l) (x l) a ≤ sign β * height p (vector V) l + mark β (L p x l) (x l) b ∧
    (mark β (L p x l) (x l) a = sign β * height p (vector V) l + mark β (L p x l) (x l) b →
      a ∈ piece p.top x l → vector V = (V.length:ℝ) • Pi.single l 1) := by
  induction V generalizing a with
  | nil =>
    have he : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,Rauzy.visits]
    change a = b at h
    rw [he,h]
    change _ ≤ sign β * row p 0 l + _ ∧ (_ = sign β * row p 0 l + _ → _)
    simp
  | cons i V ih =>
    rw [follows] at h
    obtain ⟨hm,he⟩ := marked hp hx h.1 l β
    obtain ⟨hn,hu⟩ := ih h.2
    have ht := mark_order hd (p.iet x a) (x l)
    have hv : height p (vector (i::V)) l = height p (vector [i]) l + height p (vector V) l := by
      rw [cons_vector]
      exact congrFun (map_add (row p) _ _) l
    rw [hv,mul_add]
    refine ⟨by linarith only [he,hn,ht],?_⟩

    intro hh ha
    have hi := piece_unique hx h.1 ha (hp.2.2 i).1 (hp.2.2 l).1
    subst i
    have hg : p.iet x a ∈ piece p.top x l :=
      keeps hd (show p.iet x a ∈ Ico (R p x l) (R p x l+x l) from hm)
        (by linarith only [he,hn,ht,hh])
    rw [cons_vector,vector_one,hu (by linarith only [he,hn,ht,hh]) hg,
      List.length_cons,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]

end Keel
end Riding
end Defect
end PMix.Fixed
