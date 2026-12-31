module

public import PCoeff.PrismOrigin
public import PCoeff.MosaicClassify
public import PCoeff.AbsoluteInclusion

/-! # The full-rank case at every reachable row -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}


open Mosaic

def Faithful (r : Rows (Fin k)) := ∀ y, height r y = 0 → y = 0

theorem faithful_full (B : PMix.Fixed.Absolute.Frame p) (h : k ≤ B.dim) :
    Faithful p := by
  have he : B.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_fin]
    change k ≤ Fintype.card B.support at h
    rw [Fintype.card_coe] at h
    exact le_antisymm (by simpa using Finset.card_le_univ B.support) h
  exact fun y ↦ B.pure y (fun i hi ↦ by simp [he] at hi)

theorem Faithful.transport (hf : Faithful p) (hp : p.Valid) (hw : Walk p l r) :
    Faithful r := by
  intro y hy
  have he := hf _ (ker_walk hw hp hy)
  rw [← cancel' hw y,he,map_zero]

theorem Faithful.simple (hf : Faithful p) (hp : p.Valid) : Simple p := by
  intro i j he
  have ht : atom i - atom j = 0 := hf _ (height_zero hp (fun y ↦ by
    rw [dotProduct_sub,dot_atom,dot_atom,he,sub_self]))
  by_contra hn
  have := congrFun (sub_eq_zero.mp ht) i
  simp [atom,hn] at this

theorem Faithful.solitary (hf : Faithful p) (hp : p.Valid) : Solitary p := by
  rintro r ⟨l,hw⟩
  exact (hf.transport hp hw).simple (hw.valid hp)

end Prism
end PMix.Fixed
