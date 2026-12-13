module

public import Szemeredi.WalkWeights
public import Szemeredi.Energy

/-! # Variational proof of the stationary coefficient lemma for arbitrary weights -/
@[expose] public section
noncomputable section
open Set Szemeredi.Amenable
open scoped BoundedContinuousFunction
namespace Szemeredi.Walk
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {p : Weight G} {m : Mean G}

/-- The weight of a single term controls its gap from the upper bound.
No finiteness or symmetry of the support is needed. -/
theorem StationaryFor.gap (hm : StationaryFor p m) (f : G →ᵇ ℝ)
    {B : ℝ} (hB : ∀ x, m.M (left x f) ≤ B) (h : G) :
    p.w h * (B - m.M (left h f)) ≤ B - m.M f := by
  have hs := (p.sum.mul_right B).sub (hm f)
  have hs' := hs.summable.le_tsum h (fun j _ => by
    rw [← mul_sub]
    exact mul_nonneg (p.pos j).le (sub_nonneg.mpr (hB _)))
  rwa [hs.tsum_eq,one_mul,← mul_sub] at hs'

/-- The boundedness of twice a linear statistic minus its Gram form is
an algebraic substitute for the Hilbert-space representation argument. -/
theorem StationaryFor.coefficient (hm : StationaryFor p m)
    (c : G →ᵇ ℝ) (k : G → G → (G →ᵇ ℝ))
    (hK : ∀ a b h, m.M (k (a*h) (b*h)) = m.M (k a b))
    (hshift : ∀ a b h, m.M (left h (k a b)) = m.M (k a b))
    {C : ℝ} (hb : ∀ {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ),
      energy (fun x => m.M (left x c)) (fun x y => m.M (k x y)) a t ≤ C)
    (h : G) : m.M (left h c) = m.M c := by
  let K (x y) := m.M (k x y)
  let v (x) := m.M (left x c)
  let A := {s : ℝ | ∃ n : ℕ, ∃ a : Fin n → G, ∃ t : Fin n → ℝ, energy v K a t = s}
  have ha : A.Nonempty := ⟨_,0,Fin.elim0,Fin.elim0,rfl⟩
  have hbd : BddAbove A := by
    refine ⟨C,?_⟩
    rintro _ ⟨n,a,t,rfl⟩
    exact hb a t
  let B := sSup A
  have hmax {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ) : energy v K a t ≤ B :=
    le_csSup hbd ⟨n,a,t,rfl⟩
  have hgap {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ) :
      p.w h * (B - energy v K (fun i => a i * h) t) ≤ B - energy v K a t := by
    let W := (2 : ℝ) • (∑ i, t i • left (a i) c) - ∑ i, ∑ j, (t i * t j) • k (a i) (a j)
    have hW (w) : m.M (left w W) = energy v K (fun i => a i * w) t := by
      have hh (x) : left w (left x c) = left (x*w) c := by ext; simp [left_apply,mul_assoc]
      simp only [W,energy,v,K,map_sub,map_smul,map_sum,smul_eq_mul,hh,hshift,hK]
    have he : m.M W = energy v K a t := by
      simp only [W,energy,v,K,map_sub,map_smul,map_sum,smul_eq_mul]
    simpa only [he,hW] using hm.gap W (fun w => (hW w).trans_le (hmax _ _)) h
  have hcons {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ) (g : G) (b : ℝ) :
      energy v K (Fin.cons g a) (Fin.cons b t) =
        energy v K a t + 2*b*v g - b*b*K g g -
        (∑ j, b * t j * K g (a j)) - ∑ i, t i * b * K (a i) g := by
    simp only [energy,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib]
    ring
  let b := (v h - v 1) / (|K 1 1| + 1)
  have hp := p.pos h
  have hh (x y) : K (x*h) (y*h) = K x y := hK x y h
  have hv (x) : K h (x*h) = K 1 x := by simpa using hh 1 x
  have hu (x) : K (x*h) h = K x 1 := by simpa using hh x 1
  have hd : K h h = K 1 1 := by simpa using hh 1 1
  have hz : B ≤ B - (p.w h * (2*b^2))/(p.w h + 1) := by
    apply csSup_le ha
    rintro _ ⟨n,a,t,rfl⟩
    let a' := fun i => a i * h
    have h₁ := hmax (Fin.cons 1 a) (Fin.cons (-b) t)
    have h₂ := hmax (Fin.cons h a') (Fin.cons b t)
    rw [hcons] at h₁ h₂
    simp only [a',hv,hu,hd] at h₂
    simp only [mul_neg,neg_mul,neg_neg,Finset.sum_neg_distrib] at h₁
    have hle : 2*b^2 ≤ (B-energy v K a t) + (B-energy v K a' t) := by
      have he : b * (|K 1 1|+1) = v h - v 1 := div_mul_cancel₀ _ (by positivity)
      have hg := mul_le_mul_of_nonneg_left (le_abs_self (K 1 1)) (sq_nonneg b)
      unfold a'
      linarith only [h₁,h₂,hg,congrArg (fun z => b*z) he]
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    unfold a' at hle
    linarith only [hgap a t,mul_le_mul_of_nonneg_left hle hp.le]
  have he : v h = v 1 := by
    by_contra hne
    have hn : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (by positivity)
    exact (not_lt_of_ge hz) (sub_lt_self _ (by positivity))
  have hone : left 1 c = c := by ext; simp [left_apply]
  simpa only [v,hone] using he

end Szemeredi.Walk
