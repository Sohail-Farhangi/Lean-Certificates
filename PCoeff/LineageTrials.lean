module

public import PCoeff.LineageMarks
public import PMix.StampPlate
public import PMix.StampTrial
public import PMix.StripBit
public import PMix.StripWidth

/-! # Spectral trials and strip masses -/
@[expose] public section
noncomputable section

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}


variable {R : Finset ℕ}

def plate (E : Set ℝ) (s : ℕ) (I : Fin (n+2)) (q : ℕ) (J : Fin (n+2)) (u : ℕ)
    (R : Finset ℕ) :=
  ⋃ r ∈ R.filter (· ∈ P.sieve E s I), (P.level q).floorSet J (u+r)

theorem plate_parts (hc : P.parts.embeds s q J u I)
    (hr : ∀ r ∈ R, r < P.clock s I) (E : Set ℝ) :
    MeasurableSet (P.plate E s I q J u R) ∧
    event (P.plate E s I q J u R) =
      ∑ r ∈ R.filter (· ∈ P.sieve E s I), event ((P.level q).floorSet J (u+r)) := by
  let L := R.filter (· ∈ P.sieve E s I)
  have hh (r) (h : r ∈ L) : u+r < P.clock q J :=
    (Nat.add_lt_add_left (hr _ (mem_filter.mp h).1) u).trans_le hc.1
  have hm (r) (h : r ∈ L) := (P.level q).floor_meas (hh r h)
  refine ⟨L.measurableSet_biUnion hm,event_sum L (fun r ↦ (P.level q).floorSet J (u+r))
    hm (fun i hi j hj hn ↦ ?_)⟩
  exact (P.level q).path.level_disjoint R₀.valid (P.level q).cut (hh i hi)
    (hh j hj) (fun h ↦ hn (Nat.add_left_cancel (Prod.mk.inj h).2))

theorem plate_norm (hc : P.parts.embeds s q J u I)
    (hr : ∀ r ∈ R, r < P.clock s I) (E : Set ℝ) :
    ‖event (P.plate E s I q J u R)‖ ≤ 1 := by
  have h := event_energy (P.plate_parts hc hr E).1
  have hm : μ.real (P.plate E s I q J u R) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  nlinarith

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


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
    matrixEntry (rep R₀.π (R₀.norm P.norm)) (event (P.plate E s I q J u R))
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

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}


theorem trial_bound (E : Set ℝ) (p : ℕ) (J : Fin (n+2)) (a s : ℕ)
    (I K : Fin (n+2)) (d : ℤ) (r : ℕ) :
    |P.trial E p J a s I K d r| ≤ 1 := by
  unfold trial contrast bit
  split_ifs <;> norm_num

end PMix.Lineage.Chain
end

section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Lineage.Chain

variable {n : ℕ} {R₀ : Docket n} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain R₀ x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}


theorem copy_at (s : ℕ) (I J : Fin (n+2)) :
    ∃ u, P.parts.embeds s (s+1) J u I := by
  obtain ⟨u,hu⟩ := P.full s J I
  exact ⟨u,P.parts.occ_embeds (Nat.le_succ _) hu⟩

theorem copy_scale (s : ℕ) (J : Fin (n+2)) :
    σ / D.B ≤ total (height A h ω s) * (P.level (s+1)).width J := by
  have hD := D.two
  rw [div_le_iff₀ (by linarith : 0 < D.B),mul_comm _ D.B,← mul_assoc]
  have hg := scale_up P.regular s 1
  rw [pow_one] at hg
  exact ((P.level _).mass_column P.norm (P.regular.at_height _) P.positive J).trans
    (mul_le_mul_of_nonneg_right hg ((P.level _).positive _).le)

end PMix.Lineage.Chain
end
