module

public import PCoeff.TourAction

/-! # The distinct position differences are distinct linear forms -/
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


theorem prescribe (hn : A.Nodup) (g : Fin k → ℝ) :
    ∃ x : Fin k → ℝ, ∃ t, ∀ i ∈ A, position A x i = g i - t := by
  induction A with
  | nil => exact ⟨0,0,by simp⟩
  | cons j A ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨x,t,h⟩ := ih hn
    let y := Function.update x j (t-g j)
    refine ⟨y,g j,fun i hi ↦ ?_⟩
    by_cases he : i = j
    · simp [he,position]
    have hp : position A y i = position A x i := position_congr
      (fun a ha ↦ Function.update_of_ne (show a ≠ j from fun e ↦ hj (e ▸ ha)) _ _) i
    have hi' := (List.mem_cons.mp hi).resolve_left he
    simp only [position,he,↓reduceIte,hp,h _ hi',show y j = t-g j by simp [y]]
    ring

def diff (p : Rows (Fin k)) (i j : Fin k) := readFlag p.top i - readFlag p.top j

theorem diff_eq (hp : p.Valid) (hi : i ≠ j) (he : diff p i j = diff p a b) : i = a ∧ j = b := by
  have h (g : Fin k → ℝ) : g i - g j = g a - g b := by
    obtain ⟨x,t,hx⟩ := prescribe hp.1 g
    have H (l) := hx l (hp.2.2 l).1
    have h' := DFunLike.congr_fun he x
    change position p.top x i - position p.top x j =
      position p.top x a - position p.top x b at h'
    rw [H,H,H,H] at h'
    linarith
  constructor
  · by_contra hh
    have ht := h (atom i)
    simp only [atom,hi.symm,Ne.symm hh,↓reduceIte] at ht
    split_ifs at ht <;> norm_num at ht
  · by_contra hh
    have ht := h (atom j)
    simp only [atom,hi,Ne.symm hh,↓reduceIte] at ht
    split_ifs at ht <;> norm_num at ht

end Order

end PMix.Fixed
