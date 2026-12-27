module
public import Revision.Distribute

/-! Interpolation, grid rounding and both marginal laws. -/
@[expose] public section
noncomputable section
namespace Katznelson.CompactGrid
open Finset
open MeasureTheory
open scoped ENNReal
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable [PathConnectedSpace G]
open Spacer (arc landing many closed_arc disjoint_arcs lay_out)

variable {k : ℕ} (B : Fin k → Set Torus) (hB : ∀ i, IsClosed (B i))
  (hd : Pairwise (Function.onFun Disjoint B)) (v : Fin k → G)

include hB hd in
omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem piece (i : Fin k) : ∃ f : Torus → G, Continuous f ∧
    ∀ j, ∀ x ∈ B j, f x = if j = i then v i else 1 := by
  let A := ⋃ j : {j // j ≠ i}, B j.val
  have hA : IsClosed A := isClosed_iUnion_of_finite fun j => hB _
  have he : Disjoint A (B i) := by
    rw [Set.disjoint_left]
    intro x hx hi
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hd j.property) hj hi
  obtain ⟨φ,h₀,h₁,hu⟩ := exists_continuous_zero_one_of_isClosed hA (hB i) he
  let p : Path 1 (v i) := PathConnectedSpace.somePath _ _
  refine ⟨fun x => p ⟨φ x,hu x⟩,p.continuous.comp (φ.continuous.subtype_mk _),?_⟩
  intro j x hx
  change p ⟨φ x,hu x⟩ = _
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl,show (⟨φ x,hu x⟩ : unitInterval) = 1 from Subtype.ext (h₁ hx),p.target]
  have hx' : x ∈ A := Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩
  rw [ite_eq_right hj,show (⟨φ x,hu x⟩ : unitInterval) = 0 from Subtype.ext (h₀ hx'),p.source]

include hB hd in
omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem interpolate : ∃ r : Torus → G, Continuous r ∧ ∀ i, ∀ x ∈ B i, r x = v i := by
  choose f hc hf using piece B hB hd v
  have aux (u : Finset (Fin k)) :
      ∃ r : Torus → G, Continuous r ∧
        ∀ i, ∀ x ∈ B i, r x = if i ∈ u then v i else 1 := by
    induction u using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,continuous_const,by simp⟩
    | @insert i u hi ih =>
      obtain ⟨r,hr,he⟩ := ih
      refine ⟨fun x => f i x * r x,(hc i).mul hr,fun j x hx => ?_⟩
      change f i x * r x = _
      rw [hf i j x hx,he j x hx]
      by_cases h : j = i
      · subst j; simp [hi]
      simp [h]
  simpa using aux univ

omit [PathConnectedSpace G] in
theorem dwell {δ γ : ℝ} (C : Cells (G:=G) δ k) (hγ : 0 < γ) (h₁ : γ < 1) :
    ∃ (ε : ℝ) (p : Fin k → ℝ), 0 < ε ∧
      Pairwise (Function.onFun Disjoint
        (fun i => arc (p i) (p i + γ*C.weight i + ε))) := by
  let ε := (1-γ)/(2*(k+1:ℝ))
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  let a (i : Fin k) := γ*C.weight i + 2*ε
  have ha (i : Fin k) : 0 < a i :=
    add_pos_of_nonneg_of_pos (mul_nonneg hγ.le measureReal_nonneg) (by positivity)
  have hs : ∑ i, a i ≤ 1 := by
    simp only [a,sum_add_distrib,← mul_sum,C.weights,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have heq : ε * (2*(k+1:ℝ)) = 1-γ := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨p,hp,hq,hsep⟩ := lay_out a ha hs
  refine ⟨ε,p,he,disjoint_arcs _ _ hp (fun i => ?_) (fun i j h => ?_)⟩
  · specialize hq i
    unfold a at hq
    linarith
  specialize hsep i j h
  unfold a at hsep
  linarith

theorem spacer {δ α : ℝ} (hd : 0 < δ) (ha : 0 < α) :
    ∃ (m : ℕ) (r : Torus → G), 2 ≤ m ∧ Good r m δ α := by
  classical
  obtain ⟨k,⟨C⟩⟩ := cells (G:=G) hd
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (show max 0 (1-α) < 1 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hγ,hga⟩ := max_lt_iff.mp hγ
  obtain ⟨ε,p,hε,hsep⟩ := dwell C hγ hγ'
  let B (i : Fin k) := arc (p i) (p i + γ*C.weight i + ε)
  obtain ⟨r,hr,he⟩ := interpolate B (fun _ => closed_arc _ _) hsep C.point
  obtain ⟨ρ,hρ,hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hr) δ hd
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (1/min ε ρ))
  obtain ⟨hm,hm'⟩ := max_lt_iff.mp hm
  have hm₂ : 2 ≤ m := by exact_mod_cast hm
  have hs : 1/(m:ℝ) < min ε ρ := (div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hm')
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  refine ⟨m,r,hm₂,hr,fun t u hu => hc ?_,fun t => ?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left]
    exact hu.trans_lt h₂
  have hg (i : Fin k) : (m:ℝ)*(γ*C.weight i) < (landing m t (B i)).card := by
    have hw : C.weight i ≤ 1 :=
      (single_le_sum (f := C.weight) (fun _ _ => measureReal_nonneg)
        (mem_univ i)).trans C.weights.le
    exact many (by omega) t (mul_nonneg hγ.le measureReal_nonneg)
      ((mul_le_of_le_one_right hγ.le hw).trans_lt hγ')
      (add_le_add_right h₁.le _)
  have hp (i : Fin k) : 0 < (landing m t (B i)).card := by
    have h : (0:ℝ) ≤ m*(γ*C.weight i) :=
      mul_nonneg (by positivity) (mul_nonneg hγ.le measureReal_nonneg)
    exact_mod_cast (h.trans_lt (hg i))
  let S : C.Slots γ (fun l : Fin m => r (t+l.val • root m)) :=
    ⟨by omega,hγ,fun i => landing m t (B i),hp,
      fun i j h => disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (hsep h)
        (mem_filter.mp hi).2 (mem_filter.mp hj).2),
      fun i => by rw [mul_assoc]; exact (hg i).le,
      fun i l hl => he i _ (mem_filter.mp hl).2⟩
  exact S.coupled (by linarith)

end Katznelson.CompactGrid
end
