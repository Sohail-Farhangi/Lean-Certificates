module

public import PMix.StampEntry
public import PMix.StampPlate

/-! # The matrix coefficient on a whole selected strip -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}

variable {t w : ℕ} {M : Fin (n+2)} {d : ℤ} {R : Finset ℕ}


def contrast (p : ℕ) (M : Fin (n+2)) (a s : ℕ) (K : Fin (n+2)) (l : ℕ) :=
  P.bit ((P.level p).floorSet M a) s K l -
    P.bit ((P.level p).floorSet M (a+1)) s K l

def trial (E : Set ℝ) (p : ℕ) (M : Fin (n+2)) (a s : ℕ) (I K : Fin (n+2))
    (d : ℤ) (r : ℕ) := P.bit E s I r * P.contrast p M a s K (d+r).toNat

theorem entry_plate (h₁ : P.parts.embeds s q J u I) (h₂ : P.parts.embeds s q J w K)
    (ha : a+1 < P.clock p M) (hs : p ≤ s) (E : Set ℝ)
    (hr : ∀ r ∈ R, r < P.clock s I)
    (hl : ∀ r ∈ R, 0 ≤ d+r ∧ (d+r).toNat < P.clock s K) :
    matrixEntry (rep (evenOrder n) P.norm) (event (P.plate E s I q J u R))
      (event ((P.level p).floorSet M (a+1))) ((w:ℤ)-u+d) =
      ↑((P.level q).width J * ∑ r ∈ R, P.trial E p M a s I K d r) := by
  unfold matrixEntry
  rw [(P.plate_parts h₁ hr E).2,sum_inner]
  simp only [trial,bit,ite_mul,one_mul,zero_mul,← sum_filter,mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun r hr' ↦ ?_
  have he := (mem_filter.mp hr').1
  have hu : u+r < P.clock q J := (Nat.add_lt_add_left (hr _ he) _).trans_le h₁.1
  have ht := hl r he
  exact P.entry_single h₂ ha hs hu ht.2 (d := (w:ℤ)-u+d) (by omega)

end PMix.Reversal.Chain
