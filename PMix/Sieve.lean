module

public import PMix.ChainGap

/-! # Arbitrary unions of levels and their Fourier rows -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def sieve (E : Set ℝ) (q : ℕ) (J : Fin (n+2)) : Finset ℕ :=
    (range (P.clock q J)).filter fun v ↦ (P.level q).floorSet J v ⊆ E

theorem in_sieve (hu : u ∈ P.sieve E q J) : u < P.clock q J :=
    mem_range.mp (mem_filter.mp hu).1

theorem name_mem (he : (P.level q).Names (flag E)) (hu : u < P.clock q J)
    {t : ℝ} (ht : t ∈ (P.level q).floorSet J u) :
    u ∈ P.sieve E q J ↔ t ∈ E := by
  refine ⟨fun h ↦ (mem_filter.mp h).2 ht,fun h ↦ mem_filter.mpr ⟨mem_range.mpr hu,?_⟩⟩
  intro y hy
  have hv := he J u hu t ht y hy
  by_contra hn
  simp [flag,h,hn] at hv

theorem sieve_shift (he : (P.level p).Names (flag E)) {s v : ℕ} (hs : p ≤ s) (hq : s ≤ q)
    (hu : u ∈ (P.parts.tile hq J).slots)
    (hv : v < P.parts.h s ((P.parts.tile hq J).label u)) :
    u+v ∈ P.sieve E q J ↔ v ∈ P.sieve E s ((P.parts.tile hq J).label u) := by
  have hb := P.parts.tile_embeds hq J hu
  have hl := (Nat.add_lt_add_left hv u).trans_le hb.1
  obtain ⟨t,ht⟩ := P.parts.occupied _ _ _ hl
  exact (P.name_mem (P.later_names (hs.trans hq) he) hl ht).trans
    (P.name_mem (P.later_names hs he) hv (hb.2 v hv ht)).symm

def signal (E : Set ℝ) (t : ℝ) (q : ℕ) (J : Fin (n+2)) :=
    ∑ v ∈ P.sieve E q J, phase (t*v)

theorem signal_eq (q : ℕ) (J : Fin (n+2)) (t : ℝ) :
    P.signal E t q J = ∑ v ∈ range (P.clock q J),
      if v ∈ P.sieve E q J then phase (t*v) else 0 := by
  rw [← sum_filter]
  have he : (range (P.clock q J)).filter (· ∈ P.sieve E q J) = P.sieve E q J := by
    ext v
    rw [mem_filter,mem_range]
    exact and_iff_right_of_imp P.in_sieve
  rw [he]
  rfl

theorem signal_factor (he : (P.level p).Names (flag E)) {s : ℕ} (hs : p ≤ s) (hq : s ≤ q)
    (t : ℝ) (J : Fin (n+2)) :
    P.signal E t q J = ∑ u ∈ (P.parts.tile hq J).slots,
      phase (t*u) * P.signal E t s ((P.parts.tile hq J).label u) := by
  rw [P.signal_eq]
  change (∑ v ∈ range (P.parts.h q J), if v ∈ P.sieve E q J then phase (t*v) else 0) = _
  rw [(P.parts.tile hq J).sum]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [P.signal_eq,mul_sum]
  refine sum_congr rfl fun v hv ↦ ?_
  simp only [P.sieve_shift he hs hq hu (mem_range.mp hv),Nat.cast_add,mul_add,phase_add,
    mul_ite,mul_zero]

end PMix.Reversal.Chain
