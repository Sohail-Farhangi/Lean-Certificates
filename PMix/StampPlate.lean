module

public import PMix.EventSum
public import PMix.Sieve

/-! # A localized old indicator in a specified copy of a column -/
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
  exact (P.level q).path.level_disjoint (even_valid _) (P.level q).cut (hh i hi)
    (hh j hj) (fun h ↦ hn (Nat.add_left_cancel (Prod.mk.inj h).2))

theorem plate_norm (hc : P.parts.embeds s q J u I)
    (hr : ∀ r ∈ R, r < P.clock s I) (E : Set ℝ) :
    ‖event (P.plate E s I q J u R)‖ ≤ 1 := by
  have h := event_energy (P.plate_parts hc hr E).1
  have hm : μ.real (P.plate E s I q J u R) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  nlinarith

end PMix.Reversal.Chain
