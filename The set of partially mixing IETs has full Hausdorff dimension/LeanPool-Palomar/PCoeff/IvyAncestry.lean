module

public import PCoeff.IvySplit

/-! # Every later level lies over an earlier visited label -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Ivy
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


open Tide
variable {J L : List (Arrow (Fin k))} {Y : Fin k → ℝ}


theorem ancestry (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y)
    (hn : n < (itinerary (l++J) j).length)
    (ha : a ∈ PMix.Rauzy.level p r x Y j n) :
    ∃ i ∈ itinerary J j, ∃ m < (itinerary l i).length, a ∈ PMix.Rauzy.level p q x y i m := by
  obtain ⟨b,hb,rfl⟩ := ha
  rw [itinerary_append] at hn
  obtain ⟨m,hm,o,ho,rfl⟩ := Ivy.split _ _ hn
  have hq := h.valid hp
  have ht := hl.excursion hq hY hb
  have hv := (ht.take hm.le).expand (f:=itinerary l) (hl.base_subset hq hY)
    (fun _ _ h₁ ↦ h.excursion hp hw h₁)
  refine ⟨_,List.getElem_mem hm,o,ho,_,ht.labels m hm,?_⟩
  rw [Function.iterate_add_apply,hv.arrival]

theorem separate (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y)
    (hm : m < (itinerary l i).length) (hn : n < (itinerary (l++J) j).length)
    (hi : i ∉ itinerary J j) :
    Disjoint (PMix.Rauzy.level p q x y i m) (PMix.Rauzy.level p r x Y j n) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  obtain ⟨o,ho,t,ht,hb'⟩ := ancestry h hp hw hl hY hn hb
  exact Set.disjoint_left.mp (h.level_disjoint hp hw hm ht
    (fun he ↦ hi (by rw [show i = o from congrArg Prod.fst he]; exact ho))) ha hb'

end Ivy
end RankBand
end PMix.Fixed
