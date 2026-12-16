module
public import Katznelson.ListTiling
public import Katznelson.ListResidual

/-! Reordering the span digit, low residue, and randomizing digit inside an aligned rank block proves the desired predictor bound there. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {A : Fleet}

theorem tile_order (t : ℕ) (g : ℤ → ℝ) (a : ℤ) :
    chunk ((deck A).D A (t+1)) g (((deck A).D A (t+1):ℤ)*a) =
    E (fun k : Fin (spanAt A t) => E (fun j : Panel.Pos A t =>
      E (fun d : Panel.DSlot A t => g (site a k d.val j.val)))) := by
  nth_rw 1 [level]
  rw [subblocks]
  simp only [subblocks]
  simp only [e_chunk]
  rw [E_swap]
  apply Lists.congr
  intro k
  rw [E_swap]
  apply Lists.congr
  intro j
  apply Lists.congr
  intro d
  congr 1
  simp only [site,Deck.next,end_eq,Nat.cast_mul]
  ring

variable {S : Set Profile} (P : Plan S) (h : Ready A)

def evaluate (f : Stream V → ℝ) (n : ℕ) (a : ℤ) :=
  f (move V a (display ((layout A).print P h) n))

theorem aligned_error {f : Stream V → ℝ} {B : ℝ}
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B)
    {t n : ℕ} (hn : t < n) (a : ℤ) :
    |chunk ((deck A).D A (t+1)) (evaluate P h (Panel.residual P h f t) n)
      (((deck A).D A (t+1):ℤ)*a)| ≤ Panel.err f B t := by
  rw [tile_order]
  apply E_bound
  intro k
  exact Panel.residual_small P h ⟨n,hn,a,k⟩ hf hb hp

end Katznelson.Refresh
end
