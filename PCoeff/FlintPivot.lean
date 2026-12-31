module

public import PCoeff.FlintOpen

/-! # Selecting an internal cut before the final wide-column test fails -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}

variable {L : List (Arrow (Fin k))} {D E : ℝ} {H : Fin k → ℝ}


theorem pivot (h : Walk p L r) (hw : Widths L x v)
    (hz : ∀ i, 0 < H i) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hi : Opened D E x H) (hf : ¬ Opened D E v (H ᵥ* product ℝ L)) :
    ∃ q M N y, M++N = L ∧ N ≠ [] ∧ Walk p M q ∧ Walk q N r ∧
      Widths M x y ∧ Widths N y v ∧ Opened D E y (H ᵥ* product ℝ M) ∧
        ¬ Opened (2*D) (2*E) y (H ᵥ* product ℝ M) := by
  induction h generalizing x H with
  | nil =>
    rw [hw.2] at hi
    exact (hf (by simpa [product] using hi)).elim
  | @cons p q r e L hs ht ih =>
    obtain ⟨y,hy,hv⟩ := hw
    rw [show product ℝ (e::L) = e.matrix ℝ * product ℝ L from rfl,← vecMul_vecMul] at hf
    by_cases hb : Opened D E y (H ᵥ* e.matrix ℝ)
    · have hh (i) : 0 < (H ᵥ* e.matrix ℝ) i :=
        (hz i).trans_le (by simpa [product] using Bank.increase [e] H hz i)
      obtain ⟨q',M,N,Y,hL,hN,hq,hr,hy',hv',hb',hc⟩ := ih hv hh hb hf
      refine ⟨q',e::M,N,Y,by rw [List.cons_append,hL],hN,.cons hs hq,hr,⟨y,hy,hy'⟩,hv',?_⟩
      rw [show product ℝ (e::M) = e.matrix ℝ * product ℝ M from rfl,← vecMul_vecMul]
      exact ⟨hb',hc⟩
    exact ⟨p,[],e::L,x,rfl,List.cons_ne_nil _ _,.nil p,.cons hs ht,
      ⟨hy.1,rfl⟩,⟨y,hy,hv⟩,by simpa [product] using hi,by
        simpa [product] using back hs hy hz hd he hb⟩

end Flint
end Harbor
end RankBand
end PMix.Fixed
