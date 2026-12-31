module

public import PCoeff.LineageCalibrated
public import PCoeff.TapeEndpoint

/-! # Transferring one combined exclusion test to the exact level set -/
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


def Screens (S : ℕ → Option (Parcel C)) :=
  ∃ E : List ι → ℕ → List ι → Prop, RareTest F.P E ∧
    ∀ ω, Avoids E ω → Calibrated C O (builds F S ω) ∧ Unrelated C (builds F S ω)

def Target (u : ℝ) (b : Parcel C) (Y : ℤ → Parcel C) :=
  b ∈ Plant.safe (window C.cut C.standard (test C.row C.L C.R) u) ∧
  (∀ t, t ≠ 0 → Y t ∈ Plant.safe (window C.cut C.standard (test C.row C.L C.R) u)) ∧
  (∀ z ∈ Ioo (0:ℝ) u, Clear C.cut C.standard (test C.row C.L C.R) z Y) ∧ Aim Y u

include T in
theorem tests_level (full : Peak.Full π) (ha : 0 < u)
    (hs : u < Defect.Room.fine (n+2) C.eps)
    (hf : ∀ i, F.item i ∈ Plant.safe (window C.cut C.standard (test C.row C.L C.R) u))
    (ht : Target C u b Y) (h : Screens C O M F (insertions b Y Q D R)) :
    TestsFor C.cut M F (insertions b Y Q D R) (O.levels u) := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he,fun ω hω ↦ ?_⟩
  obtain ⟨hc,hz⟩ := hr ω hω
  apply holds C.cut M C.standard F b Y T O ht.2.2.2 ω
  apply pm_left ha
  intro z he'
  apply pm_words C O (Channeled.Spot.nonflat C full) he'.1 (he'.2.trans hs) (build_eq F _ ω) hc hz
  intro v Z hv
  have hd := safe_down C.cut C.standard he'.2
  exact clear_limits C.cut C.standard _ b Y T (hd ht.1) (fun i hi ↦ hd (ht.2.1 i hi))
    (ht.2.2.1 z he') (f := fun j ↦ F.item (ω j)) (fun _ ↦ hd (hf _)) hv

end PMix.Lineage
