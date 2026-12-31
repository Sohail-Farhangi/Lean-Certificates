module

public import PCoeff.CoilUpper
public import PCoeff.CoilCore

/-! # On its active letters the positive part is the top prefix matrix -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}

open PMix.Fixed.RankBand.Relay PMix.Window


theorem zero_one (hn : X.Nodup) (i j : Fin k) :
    position X (Pi.single i 1) j = 0 ∨ position X (Pi.single i 1) j = 1 := by
  induction X with
  | nil => simp [position]
  | cons o X ih =>
    obtain ⟨ho,hn⟩ := List.nodup_cons.mp hn
    by_cases hj : j = o
    · simp [hj,position]
    rw [position,ite_eq_right hj]
    by_cases hi : o = i
    · subst o; simp [pos_other X ho]
    rw [Pi.single_eq_of_ne hi,zero_add]
    exact ih hn

theorem Spine.entry (h : Spine p L) (hp : p.Valid) (hi : i ∈ L) (hj : j ∈ L) :
    upper p i j = pw p.top i j := by
  have ha := h.flip_at hp (v:=Pi.single i 1)
    (fun t ht ↦ by rw [Pi.single_eq_of_ne (show t ≠ i from fun he ↦ ht (he ▸ hi))]) hj
  have hz : ∑ t, (Pi.single i (1:ℝ) : Fin k → ℝ) t = 1 := by simp [Pi.single_apply]
  rw [hz] at ha
  rw [upper,of_apply,basis_form,height_eq,Suspend.up,dn,pw_entry]
  by_cases he : j = i
  · subst j
    have hd := order_pair p.top hp.1 (hp.2.2 i).1 (hp.2.2 i).1
    simp only [ite_true] at hd
    simp only [Pi.single_eq_same] at ha
    rw [max_eq_right (by linarith)]
    linarith
  rw [Pi.single_eq_of_ne he] at ha
  rcases zero_one hp.1 i j with hv|hv
  · rw [max_eq_right (by linarith),hv]
  rw [max_eq_left (by linarith)]
  linarith

end Coil
end Hinge
end Prism
end PMix.Fixed
