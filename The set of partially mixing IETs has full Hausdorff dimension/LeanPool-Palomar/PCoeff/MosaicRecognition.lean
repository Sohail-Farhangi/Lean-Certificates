module

public import PCoeff.MosaicClassify

/-! # Recognizing a path by two independent height tests -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}


theorem equal_mark (hp : p.Valid) {b q m : ℕ}
    (h : keyRow p o w j = keyRow p o w i)
    (he : b + flag o j + q = m + flag o i) :
    height p (laps w b + atom j + laps w q - (laps w m + atom i)) = 0 := by
  apply height_zero hp
  intro y
  simp only [laps,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,dot_atom]
  have h₁ := congrFun h y
  unfold keyRow at h₁
  have h₂ : (b:ℝ) + flag o j + q = (m:ℝ) + flag o i := by exact_mod_cast he
  linarith only [h₁,congrArg (fun t ↦ t * height p y w) h₂]

theorem Rail.only (h : Rail p w) (u : List (Fin k)) :
    cost (height p (atom w)) u ≤ 0 ∧
    (cost (height p (atom w)) u = 0 → ∃ q, u = List.replicate q w) := by
  induction u with
  | nil => exact ⟨by simp [cost,vector,visits,dotProduct],fun _ ↦ ⟨0,rfl⟩⟩
  | cons j u ih =>
    rw [show j::u = [j]++u from rfl,cost_add,cost_one,h.hcount]
    by_cases he : j = w
    · rw [ite_eq_left he,zero_add]
      refine ⟨ih.1,fun hh ↦ ?_⟩
      obtain ⟨q,hq⟩ := ih.2 hh
      exact ⟨q+1,by simp [he,hq,List.replicate_succ]⟩
    rw [ite_eq_right he]
    exact ⟨by linarith only [ih.1],fun ht ↦ False.elim (by linarith only [ih.1,ht])⟩

end Mosaic

end PMix.Fixed
