module
public import Katznelson.Photos
public import Katznelson.CornersSaving

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M N J U P : ℕ}
abbrev Tape (n M N J U : ℕ) :=
  (Fin M → Photo n M) × (Fin N → Instruction n M) × (Fin J → Fin N × Fin n × Off n U)

variable (s : Rates n) (b : Tape n M N J U)

def pnt (t : Fin J) := run s b.1 b.2.1 (b.2.2 t).1
def idx (t : Fin J) := (b.2.2 t).2.1
def shift (t : Fin J) := decode (b.2.2 t).2.2
def sample (t : Fin J) (l : Fin M) := offset (shift b t) (pnt s b t l).1

def Suitable := ∃ j : Fin n, ∀ t, j ≤ idx b t ∧ ∀ l ∈ free b.2.1,
    (pnt s b t l).1 j = (view (b.1 l)).1 j + (Rows.milestone (U+1) t : ℝ)

def coeff (u : Fin J × Fin P) (k : Key n M P) : ℂ :=
  if k.1 = idx b u.1 then
    if k.2.2.2 = u.2 then
      ((2:ℂ)^n * weight (idx b u.1) (sample s b u.1 k.2.1) k.2.2.1) *
      phase ((pnt s b u.1 k.2.1).2 (idx b u.1))
    else 0
  else 0

theorem measure_probe [NeZero M] (z : Paint n M P) (u : Fin J × Fin P) :
    probe z id (coeff s b u) =
      (2:ℂ)^n * F z (idx b u.1) (pnt s b u.1) (shift b u.1) u.2 := by
  simp only [probe,Key,Fintype.sum_prod_type,id_eq,coeff,ite_mul,zero_mul,
    ← ite_sum_zero, sum_ite_eq',mem_univ,ite_true,F,value,mix,cell,sample,mul_sum]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro a _
  ring

end Katznelson.FiniteRotation.Table
end
