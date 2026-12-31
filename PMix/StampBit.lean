module

public import PMix.Sieve

/-! # The bit carried by an old event on a later floor -/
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


def bit (E : Set ℝ) (s : ℕ) (I : Fin (n+2)) (a : ℕ) : ℝ :=
  if a ∈ P.sieve E s I then 1 else 0

theorem bit_eq (he : (P.level s).Names (flag E)) (hr : r < P.clock s I)
    {y : ℝ} (hy : y ∈ (P.level s).floorSet I r) :
    P.bit E s I r = flag E y := by
  simp only [bit,flag,Set.indicator,P.name_mem he hr hy]

theorem bit_cut (he : (P.level s).Names (flag E)) (hr : r < P.clock s I)
    {L : Set ℝ} (hs : L ⊆ (P.level s).floorSet I r) :
    μ.real (L ∩ E) = μ.real L * P.bit E s I r := by
  by_cases h : r ∈ P.sieve E s I
  · have hen : L ⊆ E := fun _ hy ↦ (P.name_mem he hr (hs hy)).mp h
    rw [Set.inter_eq_self_of_subset_left hen,bit,ite_eq_left h,mul_one]
  have hd : Disjoint L E := Set.disjoint_left.mpr fun _ hy hz ↦
    h ((P.name_mem he hr (hs hy)).mpr hz)
  rw [Set.disjoint_iff_inter_eq_empty.mp hd,measureReal_empty,bit,ite_eq_right h,mul_zero]

end PMix.Reversal.Chain
