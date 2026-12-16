module
public import Katznelson.Light

/-! Compensate translated indices using a selected integer, which
transforms the multiplier by exactly the corresponding drift. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

theorem spin_left (a b c : Spin) : dist (a*b) (a*c) = dist b c := by
  change dist (a.val*b.val) (a.val*c.val) = dist b.val c.val
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,Spin.norm,one_mul]

theorem spin_right (a b c : Spin) : dist (a*c) (b*c) = dist a b := by
  change dist (a.val*c.val) (b.val*c.val) = dist a.val b.val
  rw [dist_eq_norm,dist_eq_norm,← sub_mul,norm_mul,Spin.norm,mul_one]

theorem shifted {m : ℕ} {p q : Spin} {k l a b : ℤ} {ε : ℝ}
    (he : l = k + b) (hp : dist q (twist m (a-b) * p) ≤ ε) :
    dist (twist m l * q) (twist m a * (twist m k * p)) ≤ ε := by
  rw [← mul_assoc,← twist_add,show a+k = l+(a-b) by omega,
    twist_add,mul_assoc,spin_left]
  exact hp

variable {ι : Type} [Fintype ι] [Nonempty ι]
  {m : ℕ} {ε : ℝ} (B : Blender (ι → Label) m ε) (S : Scale B.tol)

def lookup (f : ι → ℝ) (F : (ι → ℤ) → Spin) : Spin :=
  B.g (light S.P f) (fun v => twist B.s (∑ i, ticks S.P f v i) * F (ticks S.P f v))

def Bounded (P : ℕ) (d : ι → ℤ) := ∀ i, |d i| ≤ (P:ℤ)+1

theorem lookup_ok (a : ℤ) (f g : ι → ℝ) (F G : (ι → ℤ) → Spin) (e : ι → ℤ)
    (he : ∀ i, |e i| ≤ 1) (ht : ∀ i, Tracks S.P S.ν (f i) (g i) (e i))
    (h : ∀ d d', Bounded S.P d → Bounded S.P d' → (∀ i, d' i = d i + e i) →
      dist (G d') (twist B.s (a - ∑ i, e i) * F d) ≤ B.tol) :
    dist (lookup B S g G) (twist m a * lookup B S f F) ≤ ε := by
  refine B.ok _ _ _ _ _ (light_some _ _) (light_some _ _) (fun v =>
    light_change v (fun i => S.weight (he i) (ht i) _)) ?_
  intro v hv hv'
  have heq := tick_change S he ht hv hv'
  have hs : (∑ i, ticks S.P g v i) = (∑ i, ticks S.P f v i) + ∑ i, e i := by
    simp_rw [heq,sum_add_distrib]
  exact shifted hs (h _ _ (fun _ => pick_bound S.hp _ _) (fun _ => pick_bound S.hp _ _) heq)

variable (C : Blender Label m ε) (T : Scale C.tol)

def inspectAt (x : ℝ) (F : ℤ → Spin) : Spin :=
  C.g (mask T.P x) (fun b => twist C.s (pick T.P x b) * F (pick T.P x b))

theorem inspect_ok (a : ℤ) (x y : ℝ) (F G : ℤ → Spin) (e : ℤ)
    (he : |e| ≤ 1) (ht : Tracks T.P T.ν x y e)
    (h : ∀ d d' : ℤ, |d| ≤ (T.P:ℤ)+1 → |d'| ≤ (T.P:ℤ)+1 → d' = d + e →
      dist (G d') (twist C.s (a - e) * F d) ≤ C.tol) :
    dist (inspectAt C T y G) (twist m a * inspectAt C T x F) ≤ ε := by
  refine C.ok _ _ _ _ _ (mask_peak _ _) (mask_peak _ _) (T.weight he ht) ?_
  intro v hv hv'
  have heq := T.adjust he ht hv hv'
  exact shifted heq (h _ _ (pick_bound T.hp _ _) (pick_bound T.hp _ _) heq)

end Katznelson.FiniteRotation
end
