module

public import PCoeff.LoomDesign

/-! # The interior event set of one finite orbit -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

namespace RowArc


def pool (T : ℝ → ℝ) (a : ℝ) (m : ℕ) :=
  (Finset.range (m-1)).image (fun j ↦ T^[j+1] a)

structure Arc (T : ℝ → ℝ) (a b L : ℝ) (m : ℕ) : Prop where
  positive : 0 < m
  last : T^[m] a = b
  inject : Function.Injective (fun j : ℕ ↦ T^[j] a)
  room : ∀ j ≤ m, T^[j] a ∈ Ioo 0 L

theorem mem_pool : t ∈ pool T a m ↔ ∃ j, 0 < j ∧ j < m ∧ T^[j] a = t := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp hj
    exact ⟨j+1,by omega,by omega,rfl⟩
  rintro ⟨j,hj,hl,rfl⟩
  exact Finset.mem_image.mpr
    ⟨j-1,Finset.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hj]⟩

theorem Arc.interior (h : Arc T a b L m) (ht : t ∈ pool T a m) : t ∈ Ioo 0 L := by
  obtain ⟨j,_,hj,rfl⟩ := mem_pool.mp ht
  exact h.room j hj.le

theorem Arc.first_room (h : Arc T a b L m) : a ∈ Ioo 0 L := h.room 0 (Nat.zero_le _)

theorem Arc.last_room (h : Arc T a b L m) : b ∈ Ioo 0 L := h.last ▸ h.room m le_rfl

theorem Arc.pool_free (h : Arc T a b L m) : a ∉ pool T a m ∧ b ∉ pool T a m := by
  constructor
  · intro he
    obtain ⟨j,hj,_,hv⟩ := mem_pool.mp he
    exact hj.ne' (h.inject (show T^[j] a = T^[0] a from hv))
  intro he
  obtain ⟨j,_,hj,hv⟩ := mem_pool.mp he
  exact hj.ne (h.inject (hv.trans h.last.symm))

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
