module

public import PCoeff.HarborMeet
public import PCoeff.HarborBreak

/-! # Short meetings for every sufficiently wide branch -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}


open Prism.Hinge.Strand PMix.Window

def near (p : Rows (Fin k)) (x : Fin k → ℝ) (d : ℝ) :=
  ⋃ i, frontPart p.top x i d

theorem near_eq (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : Function.Injective (p.jump x)) (hd : 0 ≤ d) :
    near p x d = base x ∩ seam (p.iet x) (base x) d := by
  ext a
  constructor
  · intro h
    obtain ⟨i,h₀,h₁⟩ := mem_iUnion.mp h
    exact ⟨piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx _ h₀,
      (seam_piece hp hx hi hd h₀).mpr h₁⟩
  rintro ⟨ha,h⟩
  obtain ⟨i,hi'⟩ := hp.top_cover ha
  exact mem_iUnion.mpr ⟨i,hi',(seam_piece hp hx hi hd hi').mp h⟩

theorem short_meeting (hp : p.Valid) (hx : ∀ i, 0 < x i) (hs : Prism.Simple p)
    (hi : Independent x) (hd : 0 ≤ d) (hw : d ≤ x i)
    (hl : d + 2 * volume.real (errorSet p x n s) < n * d) :
    Meeting (p.iet x) (frontPart p.top x i d) (near p x d) n ∨
      Meeting (p.iet x) (near p x d) (frontPart p.top x i d) n := by
  refine connected hp hx hd (s:=s) (near_eq hp hx (inject hp hs hi) hd)
    (front_meas _ _ _ _) (subset_iUnion (fun j ↦ frontPart p.top x j d) i) ?_
  have he : frontPart p.top x i d = Ico (position p.top x i) (position p.top x i+d) := by
    ext a
    simp only [frontPart,piece,mem_inter_iff,mem_Ico,mem_Iio]
    constructor
    · exact fun h ↦ ⟨h.1.1,h.2⟩
    exact fun h ↦ ⟨⟨h.1,h.2.trans_le (add_le_add_right hw _)⟩,h.2⟩
  rwa [he,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left hd]

end Harbor
end RankBand
end PMix.Fixed
