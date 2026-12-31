module

public import PCoeff.GateTips
public import PCoeff.GroupingSignFamily

/-! # A real-normal sign test on the last part of a free word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable [Fintype ι] {P : Dictionary ι} {L : ℕ} {γ : ℝ}


theorem drop (P : Trials ι) (f : List ι → ℝ) (hd : d ≤ m) :
    P.ev j m (fun w ↦ f (w.drop (m-d))) = P.ev (j+(m-d)) d f := by
  conv_lhs => arg 3; rw [← Nat.sub_add_cancel hd]
  rw [P.split]
  refine Eq.trans ?_ (P.const j (m-d) _)
  apply P.congr
  intro u hu
  simp only [← hu,List.drop_left]

def alarm (A : ι → Square k) (V : Finset (Row k)) (w : List ι) :=
  ∃ v ∈ V, v ≠ 0 ∧ ¬ Signed (multiply A w *ᵥ v)

end PMix.Window.Gate
