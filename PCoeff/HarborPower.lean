module

public import PCoeff.HarborTransfer
public import PCoeff.FlowStretch

/-! # From a chart witness to a single large power -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}


open PMix.Fixed.Clock Edge Traverse RankBand.Harbor
variable {a : ℝ} {p : Rows (Fin k)} {M : List (Arrow (Fin k))}

theorem to_power (X : Spot C) (hp : p.Valid) (ht : Absolute p)
    (hM : Walk p M C.row) (hu : Gently C u) (h : Above C.row X.w X.z f (1-u))
    (ha : a ≤ |C.row.jump X.w ⬝ᵥ f| * (height C.row X.z ⬝ᵥ f)) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) = tick M ⬝ᵥ f ∧ a ≤ |C.row.jump X.w ⬝ᵥ f| * (n:ℝ) ∧
      volume.real (errorSet p (product ℝ M *ᵥ X.w) n (C.row.jump X.w ⬝ᵥ f)) ≤
        (2^M.length * toll C) * u := by
  have hb := source_base C.cut C.standard X.rear
  have hx := slice_normal C.cut X.front
  have hm := missed_upper C.cut C.standard C.bent C.swept X.front X.rear hu.1 h
  have hδ : C.eps ≤ ∑ i, X.w i :=
    ((C.zone.1 _ X.front).1 C.label.a).trans
      (Finset.single_le_sum (fun i _ ↦ (hx.1 i).le) (Finset.mem_univ _))
  have he := hm.trans_lt (hu.2.2.2.2.1.trans_le hδ)
  have hw := hM.width_iff.mpr (show (∀ i, 0 < X.w i) ∧
    product ℝ M *ᵥ X.w = product ℝ M *ᵥ X.w from ⟨hx.1,rfl⟩)
  obtain ⟨n,hn,hn',hh,hv⟩ := RankBand.Harbor.transfer hM hp ht hw h.1
    (fun i ↦ (height_le hb.1 i).trans_eq hb.2) he ha
  refine ⟨n,hn,hn',hh,hv.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end Spot
end Peak.Channeled
end PMix.Fixed
