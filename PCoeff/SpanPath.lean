module

public import PCoeff.SpanStrip
public import PCoeff.HazardBound

/-! # Directions with a small linear form after a victory -/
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

namespace Span

variable {φ : (Fin k → ℝ) →ₗ[ℝ] ℝ}

theorem step_bound (hx : Tall x) (he : Step p e q) (hd : 0 ≤ δ) :
    weight (gain e.winner e.loser x) (strip φ e.winner e.loser δ) ≤ (2:ℝ)^k * δ * bill x e := by
  apply (strip_bound (hx.after_gain _ _) _ _ hd).trans
  rw [gain_other _ _ he.1,gain_self]
  exact mul_le_mul_of_nonneg_left (bill_one hx e) (by positivity)

def threat (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (p : Rows (Fin k)) (x : Fin k → ℝ) (B δ : ℝ) (N : ℕ) :=
  {y | ∃ (l : List (Arrow (Fin k))), ∃ e q z, l.length < N ∧ Walk p (l++[e]) q ∧
    Widths (l++[e]) y z ∧ charge x (l++[e]) ≤ B ∧ z ∈ strip φ e.winner e.loser δ}

theorem threat_start (h : y ∈ threat φ p x B δ N) :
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
    (h : y ∈ inward e (threat φ p x B δ (N+1))) :
    bill x e ≤ B ∧ (y ∈ strip φ e.winner e.loser δ ∨
      y ∈ threat φ q (gain e.winner e.loser x) (B-bill x e) δ N) := by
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

theorem threat_bound (hx : Tall x) (hb : 0 ≤ B) (hd : 0 ≤ δ) (p : Rows (Fin k)) (N : ℕ) :
    weight x (threat φ p x B δ N) ≤ (2:ℝ)^k * δ * B := by
  induction N generalizing p B x with
  | zero =>
    have he : threat φ p x B δ 0 = ∅ := by simp [threat]
    rw [he,weight,inter_empty,measureReal_empty,mul_zero]
    exact mul_nonneg (by positivity) hb
  | succ N ih =>
    refine pair_le (p:=p) hx _ (mul_nonneg (by positivity) hb) (fun _ h ↦ threat_start h) ?_
    intro e q he
    have ht := hx.after_gain e.winner e.loser
    by_cases h : bill x e ≤ B
    · refine (positive_mono ht _ (strip φ e.winner e.loser δ ∪
        threat φ q (gain e.winner e.loser x) (B-bill x e) δ N)
        (fun _ hy hy' ↦ (threat_next he hx hy hy').2)).trans ?_
      refine (weight_union ht _ _).trans ((add_le_add (step_bound (φ:=φ) hx he hd)
        (ih ht (sub_nonneg.mpr h) q)).trans_eq ?_)
      ring
    refine (positive_mono ht _ ∅ (fun _ hy hy' ↦ (h (threat_next he hx hy hy').1).elim)).trans ?_
    rw [weight,inter_empty,measureReal_empty,mul_zero]
    exact mul_nonneg (by positivity) hb


end Span
end Hazard
end Prism
end PMix.Fixed
