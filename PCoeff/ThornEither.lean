module

public import PCoeff.ThornAcross

/-! # Finite coverage for either sign of the displacement -/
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

namespace Rain
variable {F G : Set ℝ}


theorem either (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (hs : 0 ≤ s)
    (hG : ∀ a ∈ G, Run p x f n d a)
    (hS : G ⊆ sweep (p.iet x) (base x) (near p x s) n) : volume.real G ≤ n*s := by
  rcases G.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp only [measureReal_empty]; positivity
  have hb := hS.trans (sweep_sub ..)
  have hj := fun b (h : b ∈ G) ↦ orbit_inj hp hx hi hz (hb h)
  have hn : 0 < n := by
    obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp (hS ha)
    exact lt_of_le_of_lt (Nat.zero_le j) (Finset.mem_range.mp hj)
  let t (i : Fin n) := rank (p.iet x) n a (sample (p.iet x) n a i)
  let A (i : Fin n) := G ∩ {b | rank (p.iet x) n b b = t i}
  have h₁ : G = ⋃ i, A i := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ ↦ inter_subset_left)
    intro b he
    obtain ⟨i,ht⟩ := find_start (hj b he) (hj a ha) hn
    exact mem_iUnion.mpr ⟨i,he,ht⟩
  have he (i : Fin n) : volume.real (A i) ≤ s := by
    refine small hs (fun b h ↦ (hb h.1).1) ?_
    intro b hr c ht
    exact thin hp hx hi hz (t:=t i) ⟨hb hr.1,hG b hr.1,hr.2⟩
      ⟨hb ht.1,hG c ht.1,ht.2⟩ (hS ht.1)
  rw [h₁]
  refine (measureReal_iUnion_fintype_le A).trans ((Finset.sum_le_sum (fun j _ ↦ he j)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Rain
end Harbor
end RankBand
end PMix.Fixed
