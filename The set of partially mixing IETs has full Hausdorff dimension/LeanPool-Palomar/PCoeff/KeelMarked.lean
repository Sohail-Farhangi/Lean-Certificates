module

public import PCoeff.KeelMark

/-! # The barrier potential reads a row of the absolute intersection form -/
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


theorem mark_at (hn : B.Nodup) (hf : ∀ i, i ∈ B) (hx : ∀ i, 0 < x i)
    (ha : a ∈ piece B x i) (l : Fin k) (β : Bool) :
    mark β (position B x l) (x l) a =
      sign β * position B (Pi.single i 1) l + (if β = true ∧ i ≠ l then 1 else 0) := by
  have hh := order_pair B hn (hf i) (hf l)
  by_cases hi : i = l
  · subst i
    rw [ite_eq_left rfl] at hh
    rw [mark_zero β (show a ∈ Ico (position B x l) (position B x l+x l) from ha)]
    rw [show position B (Pi.single l 1) l = 0 by linarith only [hh]]
    simp
  rw [ite_eq_right hi] at hh
  have he := prior_span B (Pi.single l 1) i
  rw [single_dotProduct,one_mul] at he
  rcases side hn hf hx ha hi with ⟨hm,hr⟩|⟨hm,hr⟩
  · have hh' : a < position B x l + x l := hr.trans (lt_add_of_pos_right _ (hx l))
    cases β <;> simp [mark,sign,hi,hr,hh'] <;> linarith only [hh,he,hm]
  have hh' : position B x l ≤ a := (le_add_of_nonneg_right (hx l).le).trans hr
  cases β <;> simp [mark,sign,hi,hr.not_gt,hh'.not_gt] <;> linarith only [hh,he,hm]

theorem marked (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : a ∈ piece p.top x i)
    (l : Fin k) (β : Bool) :
    p.iet x a ∈ piece p.bottom x i ∧
    sign β * height p (vector [i]) l =
      mark β (L p x l) (x l) a - mark β (R p x l) (x l) (p.iet x a) := by
  have hb : p.iet x a ∈ piece p.bottom x i := by
    rw [hp.iet_apply hx ha]
    rw [piece,mem_Ico] at ha ⊢
    constructor <;> linarith only [ha.1,ha.2]
  refine ⟨hb,?_⟩
  unfold L R
  rw [mark_at hp.1 (fun i ↦ (hp.2.2 i).1) hx ha,
      mark_at hp.2.1 (fun i ↦ (hp.2.2 i).2) hx hb,vector_one,height_eq,Suspend.up,dn]
  ring

end Keel
end Riding
end Defect
end PMix.Fixed
