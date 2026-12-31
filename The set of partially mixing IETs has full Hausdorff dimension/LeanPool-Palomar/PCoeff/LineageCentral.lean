module

public import PCoeff.TapeRealized
public import PCoeff.LineageScreening

/-! # The central block test: hit the endpoint and nothing below it -/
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


def detects (Y : ℤ → Parcel C) (u : ℝ) (i : ℤ) :=
  (window C.cut C.standard (test C.row C.L C.R) u).hit (unroll Y) i

def Central (u : ℝ) (Y : ℤ → Parcel C) : Prop :=
  (∃ i, detects C Y u i) ∧
  ∀ v ∈ Ioo (0:ℝ) u, ∀ j : Fin (Y 0).len, ¬ detects C Y v j

theorem clear_central (h : Central C u Y)
    (hy : ∀ i, i ≠ 0 → Y i ∈ Plant.safe (window C.cut C.standard (test C.row C.L C.R) u))
    {v : ℝ} (hv : v ∈ Ioo (0:ℝ) u) :
    Clear C.cut C.standard (test C.row C.L C.R) v Y := by
  intro t
  obtain ⟨i,j,rfl⟩ := read_exists Y t
  by_cases hi : i = 0
  · subst i
    rw [seam_zero,zero_add]
    exact h.2 v hv j
  exact safe_down C.cut C.standard hv.2 (hy i hi) (unroll Y) (seam Y i) (unroll_read Y i)
    j.val j.isLt

include M in
theorem target_of_hit :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ b Y, Central C u Y →
      b ∈ Plant.safe (window C.cut C.standard (test C.row C.L C.R) u) →
      (∀ i, i ≠ 0 → Y i ∈ Plant.safe (window C.cut C.standard (test C.row C.L C.R) u)) →
      Target C u b Y := by
  filter_upwards [caught_aim C.cut M C.standard C.clean C.bent C.swept] with u hu b Y h hb hy
  obtain ⟨i,hi⟩ := h.1
  exact ⟨hb,hy,fun _ ↦ clear_central C Y h hy,hu Y (caught_hit C.cut C.standard i hi)⟩

end PMix.Lineage
