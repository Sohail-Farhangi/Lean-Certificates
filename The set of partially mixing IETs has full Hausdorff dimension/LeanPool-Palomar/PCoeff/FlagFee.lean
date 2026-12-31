module

public import PCoeff.FlagStep
public import PCoeff.InverseBounds

/-! # An occurrence of a loser prices the corresponding flag -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


def priced (s : Side) (p : Rows (Fin k)) (z : Fin k → ℝ) (i : Fin k) :=
  if s = .bottom then up p z i else dn p z i

theorem flag_fee (h : Walk p l q) (hp : p.Valid) (hx : x ∈ cone p)
    (ht : ∀ i, t ≤ height p x i) (s : Side) (i : Fin k) :
    priced s p x i ≤ priced s q (undo l x) i ∧
    (∀ e ∈ l, e.side = s → e.loser = i → t ≤ priced s q (undo l x) i) := by
  induction h generalizing x with
  | nil =>
    have he := cancel (Walk.nil p) x
    simp only [product,List.map_nil,List.prod_nil,one_mulVec] at he
    simp [he]
  | @cons p r q e l he h ih =>
    have h₁ := Walk.cons he (Walk.nil r)
    have h₂ := cancel h₁ x
    have hs := signed he hp (undo [e] x)
    simp only [product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h₂
    rw [h₂] at hs
    have hr := he.valid hp
    have hy := undo_cone h₁ hp hx
    have hl := ih hr hy (fun j ↦ (ht j).trans (height_mono h₁ hp hx j))
    rw [show e::l = [e]++l from rfl,undo_append h₁ h]
    have hh := flags_inc hs hx i
    refine ⟨le_trans ?_ hl.1,fun f hf hf' hf'' ↦ ?_⟩
    · unfold priced
      split
      · exact hh.1
      exact hh.2
    rcases List.mem_cons.mp hf with rfl|hf
    · refine le_trans ?_ hl.1
      rw [priced,(flag_step hs i).1,(flag_step hs i).2]
      cases s
      · simpa [hf',hf''] using le_add_of_nonneg_of_le (hx.2 i) (ht f.winner)
      simpa [hf',hf''] using le_add_of_nonneg_of_le (hx.1 i) (ht f.winner)
    exact hl.2 f hf hf' hf''

end Suspend

end PMix.Fixed
