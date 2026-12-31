module

public import PCoeff.LineageScreening
public import PCoeff.ClockNear

/-! # Installing the exact-level lower pressure bound from arithmetic screens -/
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


def Prepared (u : ℝ) :=
  ∃ (b : Parcel C) (Y : ℤ → Parcel C) (Q : ℕ → ℕ) (d : ℝ),
    Target C u b Y ∧ (Set.range Y).Finite ∧ (∀ i, 0 < Q i) ∧
    (∀ i j, i < j → 2*Q i ≤ Q j) ∧ 0 < d ∧
    ∀ {δ : ℝ} {Z D R}, 0 < δ → δ ≤ d →
      Layout (Beds.length Q) δ Z D R → Screens C O M F (insertions b Y Q D R)

theorem plant_level (full : Peak.Full π) (ha : 0 < u)
    (hs : u < Defect.Room.fine (n+2) C.eps)
    (hf : ∀ i, F.item i ∈ Plant.safe (window C.cut C.standard (test C.row C.L C.R) u))
    (h : Prepared C O M F u) : plantable C.cut M F (O.levels u) := by
  obtain ⟨b,Y,Q,d,ht,hy,hQ,hg,hd,he⟩ := h
  refine ⟨b,Y,Q,d,hy,hQ,hg,hd,?_⟩
  intro δ Z D R hδ hδ' hh
  exact tests_level C O M F b Y hh full ha hs hf ht (he hδ hδ' hh)

end PMix.Lineage
