module

public import PCoeff.LoomPad

/-! # Removing the outer bracketing hypothesis by unfolding to a positive loop -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}


theorem above (hr : Standard r) (hs : Solitary r) (h : Reach r p)
    (hz : ∀ o, 0 < height r z o) (hl : Walk p l q) (hw : Widths l x X)
    (hj : q.jump X w = -d) (hd : 0 < d) (hwide : 2*d < X w) (ht : ∑ i, X i ≤ t)
    (hu : U ≠ []) (hf : follows p x U t (t-d))
    (hk : height p (vector U - product ℝ l *ᵥ Pi.single w 1) = 0) :
    vector U = product ℝ l *ᵥ Pi.single w 1 := by
  obtain ⟨M,y,j,hM,hY,ha,hv⟩ := pad hr h hw.positive
  have hx := h.valid hr.1
  have hh : Widths (M++l) y X := by
    apply (hM.append hl).width_iff.mpr
    refine ⟨(hl.width_iff.mp hw).1,?_⟩
    rw [product_append,← mulVec_mulVec,← (hl.width_iff.mp hw).2]
    exact (hM.width_iff.mp hY).2
  have ht₁ : t ≤ ∑ i, x i := by
    obtain ⟨i,V,rfl⟩ := List.exists_cons_of_ne_nil hu
    exact (piece_subset_base hx.1 (fun i ↦ (hx.2.2 i).1) hw.positive i hf.1).2.le
  have hh' := through hr hs (reach_self _) hz (hM.append hl) hh hj hd hwide ht
    (ht₁.trans ha) (hv l w) (unfold_ne M hu) (Edge.lift hM hr.1 hY hf) (by
      rw [unfold_vector,product_append,← mulVec_mulVec,← mulVec_sub]
      exact ker_walk hM hr.1 hk)
  rw [unfold_vector,product_append,← mulVec_mulVec] at hh'
  have hh'' := congrArg (undo M) hh'
  rwa [cancel' hM,cancel' hM] at hh''

end Thread

end Hinge

end Prism
end PMix.Fixed
