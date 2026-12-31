module

public import PCoeff.LineageProbeMotion
public import PMix.StampBit
public import PMix.StampPull
public import PMix.StampEntry

/-! # Old indicator bits observed in a copied block -/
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

end PMix.Lineage.Chain
end

section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Lineage
open PMix.Wedge PMix.Window PMix.Rauzy

variable {n : ℕ} {R₀ : Docket n} {h x : Row (n+2)} {σ δ : ℝ}

namespace Stage
variable (V : Stage R₀ x h σ) {p q : Plane} {i : Fin (n+2)} {m : ℕ}

variable {a b : ℕ} {y : ℝ}

open PMix.Motion
open scoped InnerProductSpace


theorem time_up (d : ℤ) (he : d + a = b) : signed d * up b = up a := by
  change Multiplicative.ofAdd (d + -(b:ℤ)) = Multiplicative.ofAdd (-(a:ℤ))
  congr 1
  omega

theorem move_signed (hx : Normalized x) (d : ℤ)
    (ha : a < (itinerary V.word i).length) (hb : b < (itinerary V.word i).length)
    (he : d + a = b) :
    rep R₀.π (R₀.norm hx) (signed d) (event (V.floorSet i b)) = event (V.floorSet i a) := by
  rw [← V.move hx hb,← V.move hx ha,← time_up d he,map_mul]
  rfl

theorem pull_prev (hx : Normalized x) (hb : a+1 < (itinerary V.word i).length) :
    rep R₀.π (R₀.norm hx) (step 1) (event (V.floorSet i (a+1))) = event (V.floorSet i a) :=
  V.move_signed hx 1 (by omega) hb (by omega)

theorem paired_signed (hx : Normalized x) (d : ℤ)
    (ha : a < (itinerary V.word i).length) (hb : b < (itinerary V.word i).length)
    (he : d + a = b) (g : PMix.Motion.V) :
    ⟪event (V.floorSet i a),rep R₀.π (R₀.norm hx) (signed d) g⟫_ℂ =
      ⟪event (V.floorSet i b),g⟫_ℂ := by
  rw [← V.move_signed hx d ha hb he]
  exact (rep R₀.π (R₀.norm hx) (signed d)).inner_map_map _ _

end Stage
end PMix.Lineage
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


theorem bit_pair (hc : P.parts.embeds s q J w K) (hb : (P.level s).Names (flag B))
    (hm : MeasurableSet B) (hl : l < P.clock s K) :
    ⟪event ((P.level q).floorSet J (w+l)),event B⟫_ℂ =
      ↑((P.level q).width J * P.bit B s K l) := by
  have hu : w+l < P.clock q J := (Nat.add_lt_add_left hl w).trans_le hc.1
  rw [event_pair ((P.level q).floor_meas hu) hm,P.bit_cut (L := (P.level q).floorSet J (w+l)) hb hl (hc.2 l hl),
    (P.level q).mass P.norm hu]

theorem entry_single (hc : P.parts.embeds s q J w K)
    (ha : a+1 < P.clock p M) (hs : p ≤ s)
    (hr : r < P.clock q J) (hl : l < P.clock s K) (hd : d + r = ↑(w+l)) :
    matrixEntry (rep R₀.π (R₀.norm P.norm))
      (event ((P.level q).floorSet J r)) (event ((P.level p).floorSet M (a+1))) d =
      ↑((P.level q).width J *
        (P.bit ((P.level p).floorSet M a) s K l -
         P.bit ((P.level p).floorSet M (a+1)) s K l)) := by
  have hu : w+l < P.clock q J := (Nat.add_lt_add_left hl w).trans_le hc.1
  have ha' := Nat.lt_of_succ_lt ha
  have h₁ := P.later_names hs (P.start_name ha')
  have h₂ := P.later_names hs (P.start_name ha)
  rw [matrixEntry,(P.level p).pull_prev P.norm ha,
    (P.level q).paired_signed P.norm d hr hu hd,inner_sub_right,
    P.bit_pair hc h₁ ((P.level p).floor_meas ha') hl,
    P.bit_pair hc h₂ ((P.level p).floor_meas ha) hl,mul_sub,Complex.ofReal_sub]

end PMix.Lineage.Chain
end
