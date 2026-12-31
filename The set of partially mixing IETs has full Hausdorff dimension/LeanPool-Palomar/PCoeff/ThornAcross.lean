module

public import PCoeff.ThornShift
public import PCoeff.ThornMass

/-! # An arbitrary width at the prescribed word length -/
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


theorem across (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (hd : 0 < d) (hs : 0 ≤ s)
    (hG : ∀ a ∈ G, Run p x f n d a)
    (hS : G ⊆ sweep (p.iet x) (base x) (near p x s) n) : volume.real G ≤ n*s := by
  rcases G.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp only [measureReal_empty]; positivity
  have hb := hS.trans (sweep_sub ..)
  have hj := fun b (h : b ∈ G) ↦ orbit_inj hp hx hi hz (hb h)
  obtain ⟨D⟩ := board hp hx hd (hG a ha) (hj a ha)
  have he (j : Fin n) : volume.real (D.fibre G j) ≤ s := by
    rw [Board.fibre,measureReal_def,measure_preimage_add_right,← measureReal_def]
    refine small hs (fun b h ↦ (hb h.1).1) ?_
    intro b hr c ht
    exact thin hp hx hi hz (t:=D.record j) ⟨hb hr.1,hG b hr.1,hr.2⟩
      ⟨hb ht.1,hG c ht.1,ht.2⟩ (hS ht.1)
  refine (D.cover G hj).trans ((Finset.sum_le_sum (fun j _ ↦ he j)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Rain
end Harbor
end RankBand
end PMix.Fixed
