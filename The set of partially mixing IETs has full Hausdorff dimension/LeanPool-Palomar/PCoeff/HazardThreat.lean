module

public import PCoeff.HazardBranch
public import PCoeff.HazardImmediate

/-! # The first narrow victory with bounded logarithmic cost -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


def threat (p : Rows (Fin k)) (x : Fin k → ℝ) (B δ : ℝ) (N : ℕ) :=
  {y | ∃ (l : List (Arrow (Fin k))), ∃ e q z, l.length < N ∧ Walk p (l++[e]) q ∧
    Widths (l++[e]) y z ∧ charge x (l++[e]) ≤ B ∧ z ∈ narrow e.winner e.loser δ}

theorem threat_start (h : y ∈ threat p x B δ N) :
    ∃ e q, Step p e q ∧ y ∈ raw [e] := by
  obtain ⟨l,e,q,z,_,hu,hv,_⟩ := h
  have he : ∃ f b, l++[e] = f::b := by cases l <;> simp
  obtain ⟨f,b,hb⟩ := he
  rw [hb] at hu hv
  cases hu with
  | cons hs _ =>
    obtain ⟨v,ht,_⟩ := hv
    exact ⟨f,_,hs,v,(hs.width_iff.mp ht).1,by
      simpa [product] using (hs.width_iff.mp ht).2.symm⟩

theorem threat_next (he : Step p e q) (hx : Tall x) (hy : ∀ m, 0 < y m)
    (h : y ∈ inward e (threat p x B δ (N+1))) :
    bill x e ≤ B ∧ (y ∈ narrow e.winner e.loser δ ∨
      y ∈ threat q (gain e.winner e.loser x) (B-bill x e) δ N) := by
  obtain ⟨l,f,r,z,hl,hu,hv,hb,hn⟩ := h
  have hs : WidthStep e (e.matrix ℝ *ᵥ y) y := he.width_iff.mpr ⟨hy,rfl⟩
  cases l with
  | nil =>
    cases hu with
    | cons hf _ =>
      obtain ⟨v,ht,_,rfl⟩ := hv
      obtain ⟨rfl,rfl,rfl⟩ := he.agree hf hs ht
      rw [List.nil_append,charge_cons hx,charge,final_nil,sub_self,add_zero] at hb
      exact ⟨hb,Or.inl hn⟩
  | cons g l =>
    cases hu with
    | cons hg hw =>
      obtain ⟨v,ht,hw'⟩ := hv
      obtain ⟨rfl,rfl,rfl⟩ := he.agree hg hs ht
      rw [List.cons_append,charge_cons hx] at hb
      exact ⟨(le_add_of_nonneg_right (charge_pos (hx.after_gain _ _) _)).trans hb,
        Or.inr ⟨l,f,r,z,Nat.lt_of_succ_lt_succ hl,hw,hw',le_sub_iff_add_le'.mpr hb,hn⟩⟩

end Hazard
end Prism
end PMix.Fixed
