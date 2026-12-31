module

public import PCoeff.LineagePrepared

/-! # The pressure insertion criterion on one channel -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Beds PMix.Fixed.Radial
variable {π : Equiv.Perm (Fin (n+2))} (C : Channeled π) (O : Origin C.row)
  {a p u : ℝ} {ι : Type} [Fintype ι]

variable (M : Margin C.row C.L C.R a) (F : Free (gauge C.cut M) p ι)
  (b : Parcel C) (Y : ℤ → Parcel C) {Q D : ℕ → ℕ} {R : Set (ℕ × ℕ)} {δ : ℝ} {N : ℕ}
  (T : Layout (Beds.length Q) δ N D R)


def EquippedAt (u p : ℝ) :=
  ∃ q : ℕ, 0 < q ∧ ∀ᶠ m in atTop, ∃ U : Finset (Block C.row C.L C.R (m*q)),
    ↑U ⊆ (window C.cut C.standard (test C.row C.L C.R) u).safe (m*q) ∧
    ∀ {ι : Type} [Fintype ι] (F : Free (gauge C.cut M) p ι),
      offers C.cut M F U →
      (∀ i, F.item i ∈ Plant.safe (window C.cut C.standard (test C.row C.L C.R) u)) →
      Prepared C O M F u

def Sufficient :=
  ∃ l : ℝ, l < ((n+2 : ℕ):ℝ) ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
    ∀ p ∈ Ico a ((n+2 : ℕ):ℝ), l < p → EquippedAt C O M u p

theorem install {g : Bool} (full : Peak.Full π) (hg : O.CleanOrder g)
    (B : Boundary C.cut M (window C.cut C.standard (test C.row C.L C.R)))
    (h : Sufficient C O M) :
    (sectionOf C.cut M _ B).Insert Set.univ g := by
  obtain ⟨l,hl,hd⟩ := h
  apply insert_levels_of_near C.cut M C.standard C.clean _ O B hg hl
  filter_upwards [hd,self_mem_nhdsWithin,
    (eventually_lt_nhds (Defect.Room.fine_pos (n+2) C.small)).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))] with u hu ha hs p hp hpl
  obtain ⟨q,hq,ht⟩ := hu p hp hpl
  refine ⟨q,hq,?_⟩
  filter_upwards [ht] with m hm
  obtain ⟨U,hU,he⟩ := hm
  exact ⟨U,hU,fun F ho hf ↦ plant_level C O M F full ha hs hf (he F ho hf)⟩

end PMix.Lineage
