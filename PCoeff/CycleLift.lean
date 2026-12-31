module

public import PCoeff.CycleNonneg
public import PCoeff.WheelExact

/-! # Stabilization of the lifted-prefix criterion -/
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

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

namespace Cycle
open Wheel
variable {P Q J : List (Fin k)}


def Clear (J : List (Fin k)) (z : Fin k → ℝ) :=
  ∀ P Q, J = P++Q → P ≠ [] → Q ≠ [] → spanLen P z ≠ 0

theorem lift (h : Germ S q z) (hf : Free z) (hu : ∀ m ∈ S, 0 < Suspend.up q z m)
    (ha : q.top = A ++ i::(J++[w])) (hb : q.bottom = B++[w,i])
    (hj : ∀ m ∈ J, m ∈ S) (hz : spanLen J z = 0)
    (hi : 0 < z i) (hw : z w < 0) (ht : (∑ m, z m) = z i + z w)
    (hc : Clear J z) : Lifted J z := by
  rintro P Q rfl hp hq
  obtain ⟨m,hm⟩ : ∃ m, m ∈ P := by cases P <;> simp_all
  have H : Live S q z := ⟨h,hf,hu⟩
  exact lt_of_le_of_ne (H.nonneg ⟨_,hj _ (List.mem_append_left Q hm)⟩ ha hb hj hz hi hw ht)
    (Ne.symm (hc P Q rfl hp hq))

theorem stable {ι : Type} {f : Filter ι} {Z : ι → Fin k → ℝ}
    (h : Lifted J z) (ht : Tendsto Z f (𝓝 z)) : ∀ᶠ n in f, Lifted J (Z n) := by
  have H : ∀ᶠ n in f, ∀ t : Fin (J.length+1), 0 < spanLen (J.take t) z →
      0 < spanLen (J.take t) (Z n) := by
    refine eventually_all.mpr fun t ↦ eventually_all.mpr fun hp ↦ ?_
    have hc (L : List (Fin k)) : Continuous (fun x : Fin k → ℝ ↦ spanLen L x) := by
      induction L with
      | nil => simp [spanLen]; exact continuous_const
      | cons i L ih =>
        simp only [spanLen,List.map_cons,List.sum_cons] at ih ⊢
        exact (continuous_apply i).add ih
    exact ((hc _).continuousAt.tendsto.comp ht).eventually (lt_mem_nhds hp)
  filter_upwards [H] with n hn P Q he hp hq
  have hn' := hn ⟨P.length,by simp [he]⟩
  simp only [he,List.take_left] at hn'
  exact hn' (h P Q he hp hq)

end Cycle

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
