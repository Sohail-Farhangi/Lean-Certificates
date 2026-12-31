module

public import PCoeff.TourAction

/-! # Repeating a transvection on a standard loop -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


def growsAt (p : Rows (Fin k)) (a : Fin k) (A : List (Fin k)) (m : ℕ)
    (l : List (Arrow (Fin k))) :=
  Walk p l p ∧ ∀ x : Fin k → ℝ, product ℝ l *ᵥ x = x + (m * spanLen A x) • atom a

theorem powers (hl : Walk p (arrows s a A.reverse) p) (ha : a ∉ A) (m : ℕ) :
    ∃ l, growsAt p a A m l := by
  induction m with
  | zero => exact ⟨[],Walk.nil _,fun x ↦ by simp [product]⟩
  | succ m ih =>
    obtain ⟨l,hh,he⟩ := ih
    have hn : a ∉ A.reverse := by simpa using ha
    refine ⟨l++arrows s a A.reverse,hh.append hl,fun x ↦ ?_⟩
    have h₁ : spanLen A (product ℝ (arrows s a A.reverse) *ᵥ x) = spanLen A x :=
      spanLen_congr (fun i hi ↦ run_other (i:=i) (a:=a) s (fun h ↦ ha (h ▸ hi)) _ _)
    rw [product_append,← mulVec_mulVec,he,h₁,run_apply _ hn,
      show spanLen A.reverse x = spanLen A x by simp [spanLen],
      Nat.cast_succ,add_mul,one_mul,add_comm ((m:ℝ)*_),add_smul,add_assoc]

end Order

end PMix.Fixed
