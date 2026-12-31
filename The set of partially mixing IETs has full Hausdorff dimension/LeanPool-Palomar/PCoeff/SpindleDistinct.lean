module

public import PCoeff.SpindlePrior

/-! # No short return between selected levels inside a common jump interval -/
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


namespace Spindle
open Prism

open Harbor Tide Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


variable {g : ℝ} {A₀ B₀ F : Set ℝ} {m₁ m₂ : ℕ}


variable {o w : Fin k}

theorem distinct (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (ha : a ∈ piece q.top y o) (hb : b ∈ piece q.top y w)
    (ho : m₁ < (itinerary l o).length) (hw' : m₂ < (itinerary l w).length)
    (hc : o = w → m₁ = m₂)
    (hs : StringAt q y i g b n) (hg : 0 < g) (hd : a < b + g)
    (hr : 0 < m) (hm : m ≤ n*(itinerary l i).length) :
    (p.iet x)^[m] ((p.iet x)^[m₁] a) ≠ (p.iet x)^[m₂] b := by
  intro he
  have ht := (hp.iet_injOn hw.positive).iterate (hp.iet_mapsTo hw.positive)
  have ha' := h.level_base hp hw o m₁ (mem_image_of_mem _ ha)
  rcases le_or_gt m m₂ with hl|hl
  · have he' : (p.iet x)^[m₁] a = (p.iet x)^[m₂-m] b := by
      apply ht m ha' (h.level_base hp hw w _ (mem_image_of_mem _ hb))
      rw [← Function.iterate_add_apply _ m (m₂-m),Nat.add_sub_of_le hl,he]
    obtain ⟨h₁,h₂,_⟩ := equal h hp hw ha hb ho (by omega) he'
    have := hc h₁
    omega
  obtain ⟨r,hr',hrn,t,ht',he'⟩ := hs.prior h hp hw (m:=m-m₂) (by omega) (by omega)
  have hv := hs.fit r hr' hrn
  have he₁ : (p.iet x)^[m₁] a = (p.iet x)^[t] (b+r*g) := by
    apply ht m ha' (h.level_base hp hw i _ (mem_image_of_mem _ hv))
    rw [he]
    conv_rhs => rw [← Nat.add_sub_of_le hl.le,Function.iterate_add_apply,he']
  have he₂ := (equal h hp hw ha hv ho ht' he₁).2.2
  have h₀ : 1 ≤ (r:ℝ) := by exact_mod_cast hr'
  linarith only [he₂,hd,le_mul_of_one_le_left hg.le h₀]

end Spindle
end RankBand
end PMix.Fixed
