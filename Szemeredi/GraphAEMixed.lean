module
public import Szemeredi.GraphAERows
public import Szemeredi.Paper

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Szemeredi
universe u v

/-! # Correlations in both conventions and with actions modulo null sets

Literal direct images use pointwise actions. For actions specified
only almost everywhere, use preimages or choose the simultaneous
pointwise version first. -/

variable {k : ℕ} {G : Type u} [Group G] {X : Type v} [MeasurableSpace X]

namespace CrossActions
variable (C : CrossActions k G X)

def applyForward (l : List (Fin k)) (g : G) (x : X) := l.foldl (fun z i => C.T i g z) x

theorem combine_forward (l : List (Fin k)) (g : G) (x : X) :
    C.combine l (fun _ => g⁻¹) (C.applyForward l g x) = x ∧
    C.applyForward l g (C.combine l (fun _ => g⁻¹) x) = x := by
  induction l generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    have he (z) : C.applyForward (i :: l) g z = C.applyForward l g (C.T i g z) := rfl
    constructor
    · rw [he,combine_cons,(ih _).1,← C.mul,inv_mul_cancel,C.one]
    · rw [he,combine_cons,← C.mul,mul_inv_cancel,C.one,(ih _).2]

/-- The prefix in the order of application from the abstract. -/
def applied (j : Fin (k+1)) (g : G) :=
  C.applyForward ((List.finRange k).filter (fun i => i.val < j.val)) g

def forwardCorrelation (A : Set X) (g : G) :=
  C.μ.real (⋂ j : Fin (k+1), C.applied j g '' A)

theorem applied_image (A : Set X) (j : Fin (k+1)) (g : G) :
    C.applied j g '' A = C.cumulative j g⁻¹ ⁻¹' A := by
  let l := (List.finRange k).filter (fun i => i.val < j.val)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change C.combine l (fun _ => g⁻¹) (C.applyForward l g y) ∈ A
    rwa [(C.combine_forward l g y).1]
  · intro hx
    exact ⟨_,hx,(C.combine_forward l g x).2⟩

theorem forward_eq {A : Set X} (ha : MeasurableSet A) :
    C.forwardCorrelation A = C.joint.reordered.corr A := by
  funext g
  rw [← PSystem.corr_reordered _ ha,C.joint_corr,forwardCorrelation]
  simp only [C.applied_image,ofPred_forall]
  rfl

end CrossActions

theorem Rich.cap {r : ℕ} {η : ℝ} {R Q : ℕ → ℕ} {γ : ℕ → ℝ} {N : Set G}
    (h : Rich r η R Q γ N) :
    BothOrders r (min η 1) R Q (fun s => min (γ s) 1) N := by
  apply Rich.both
  refine ⟨h.1,(min_le_left _ _).trans h.2.1,?_⟩
  intro s hs l hl
  obtain ⟨w,hw,hs',hn,hq,hγ⟩ := h.2.2 s hs l hl
  exact ⟨w,hw,hs',hn,hq,(min_le_left _ _).trans hγ⟩

/-- One common threshold and one common sequence of bounds cover all
block orders, both product orders, either correlation convention for
pointwise actions, and preimage correlations for almost-everywhere actions. -/
theorem mixed_all_conventions (k : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ (r : ℕ) (ε η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ),
      0 < r ∧ 0 < ε ∧ 0 < η ∧ η ≤ 1 ∧
      (∀ s, s ≤ R s ∧ 0 < Q s ∧ 0 < γ s ∧ γ s ≤ 1) ∧
      ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MeasurableSpace X],
        (∀ (C : CrossActions k G X) (A : Set X), MeasurableSet A → δ ≤ C.μ.real A →
          ∀ t ≤ ε, BothOrders r η R Q γ (above (C.correlation A) t) ∧
            BothOrders r η R Q γ (above (C.forwardCorrelation A) t)) ∧
        (∀ (C : AECrossActions k G X) (A : Set X), MeasurableSet A → δ ≤ C.μ.real A →
          ∀ t ≤ ε, BothOrders r η R Q γ (above (C.corr A) t)) := by
  obtain ⟨r,ε,η,R,Q,γ,hr,he,hη,hg,h⟩ := mixed_szemeredi.{u,v} k δ hd
  refine ⟨r,ε,min η 1,R,Q,fun s => min (γ s) 1,hr,he,lt_min hη zero_lt_one,min_le_right _ _,
    fun s => ⟨(hg s).1,(hg s).2.1,lt_min (hg s).2.2 zero_lt_one,min_le_right _ _⟩,?_⟩
  intro H _ _ Y _
  have hu (P : PSystem k H Y) (A : Set Y) (ha : MeasurableSet A) (hm : δ ≤ P.μ.real A)
      (t : ℝ) (ht : t ≤ ε) :=
    ((h H Y P A ha hm).mono (above_anti _ ht)).cap
  constructor
  · intro C A ha hm t ht
    have hc : C.joint.corr A = C.correlation A := funext (C.joint_corr A)
    rw [← hc,C.forward_eq ha]
    exact ⟨hu C.joint A ha hm t ht,hu C.joint.reordered A ha hm t ht⟩
  · intro C A ha hm t ht
    obtain ⟨D,hD,_,hc⟩ := C.strictify
    rw [← hc A]
    exact hu D.joint A ha (show δ ≤ D.μ.real A by rwa [hD]) t ht

attribute [local instance] Ultrafilter.mul

theorem AECrossActions.quantitative [Countable G] (C : AECrossActions k G X)
    {δ : ℝ} (hd : 0 < δ) {A : Set X} (ha : MeasurableSet A) (hm : δ ≤ C.μ.real A)
    (p : Ultrafilter G) (hp : p*p = p) :
    ∃ c : ℝ, Tendsto (C.corr A) p (𝓝 c) ∧ Simplex.envelope k δ ≤ c ∧
      δ / (2-δ) * Simplex.removal k (δ/2) ≤ Simplex.envelope k δ ∧
      0 < δ / (2-δ) * Simplex.removal k (δ/2) := by
  obtain ⟨D,hD,_,hc⟩ := C.strictify
  rw [← hc A]
  exact Simplex.quantitative_recurrence hd D.joint ha
    (show δ ≤ D.μ.real A by rwa [hD]) p hp

end Szemeredi
