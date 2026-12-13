module
public import Szemeredi.WAPComplex

/-! # States on the complex WAP algebra and their contents -/
@[expose] public section
noncomputable section
open Set Szemeredi.Bebutov
open scoped BoundedContinuousFunction
namespace Szemeredi.Amenable.ComplexWAP

variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S] [Countable S]

def incl (f : weakAlgebra S) : algebra S :=
  ⟨embed f.val,embedded.mpr f.prop⟩

def re (f : algebra S) : weakAlgebra S :=
  ⟨Bebutov.realPart f.val,(parts.mp f.prop).1.weak_right⟩

def im (f : algebra S) : weakAlgebra S :=
  ⟨imagPart f.val,(parts.mp f.prop).2.weak_right⟩

def actL (s : S) (f : algebra S) : algebra S := ⟨left s f.val, Weak.left f.prop s⟩
def actR (s : S) (f : algebra S) : algebra S := ⟨right s f.val, Weak.right f.prop s⟩

structure State (S : Type*) [Monoid S] [TopologicalSpace S]
    [DiscreteTopology S] [Countable S] where
  M : ↥(algebra S) →ₗ[ℂ] ℂ
  normed : M 1 = 1
  positive : ∀ f : weakAlgebra S, (∀ s, 0 ≤ f.val s) → ∃ r : ℝ, 0 ≤ r ∧ M (incl f) = r

namespace State

def Left (m : State S) := ∀ s f, m.M (actL s f) = m.M f
def Right (m : State S) := ∀ s f, m.M (actR s f) = m.M f
def Invariant (m : State S) := m.Left ∧ m.Right

theorem incl_one : incl (1 : weakAlgebra S) = 1 := by
  apply Subtype.ext
  change embed (1 : S →ᵇ ℝ) = 1
  ext x
  simp [embed]

theorem incl_add (f g : weakAlgebra S) : incl (f+g) = incl f + incl g :=
  Subtype.ext (map_add embed f.val g.val)

theorem incl_smul (c : ℝ) (f : weakAlgebra S) : incl (c • f) = (c : ℂ) • incl f := by
  apply Subtype.ext
  change embed (c • f.val) = (c : ℂ) • embed f.val
  rw [map_smul]
  ext s
  exact Complex.real_smul

def real (m : State S) : WAPMean S where
  M := {
    toFun f := (m.M (incl f)).re
    map_add' := fun f g => by rw [incl_add,map_add,Complex.add_re]
    map_smul' := fun c f => by rw [incl_smul,map_smul]; simp }
  normed := by
    change (m.M (incl 1)).re = 1
    rw [incl_one,m.normed,Complex.one_re]
  positive f hf := by
    obtain ⟨r,hr,he⟩ := m.positive f hf
    change 0 ≤ (m.M (incl f)).re
    rwa [he,Complex.ofReal_re]

variable {m : State S}

theorem Left.real (h : m.Left) : m.real.Left := fun s f => congrArg Complex.re (h s (incl f))

theorem Right.real (h : m.Right) : m.real.Right := fun s f => congrArg Complex.re (h s (incl f))

theorem Invariant.real (h : m.Invariant) : m.real.Invariant := ⟨h.1.real,h.2.real⟩

theorem eval (m : State S) (f : weakAlgebra S) : m.M (incl f) = (m.real.M f : ℂ) := by
  let c := ‖f.val‖
  have h (s : S) : 0 ≤ (f + c • (1 : weakAlgebra S)).val s := by
    change 0 ≤ f.val s + c * 1
    have hb : |f.val s| ≤ c := by simpa only [Real.norm_eq_abs] using f.val.norm_coe_le_norm s
    rw [mul_one]
    linarith [(abs_le.mp hb).1]
  obtain ⟨r,_,he⟩ := m.positive _ h
  rw [incl_add,incl_smul,incl_one,map_add,map_smul,m.normed,smul_eq_mul,mul_one] at he
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im he
    simpa using hi

theorem reconstruct (m : State S) (f : algebra S) :
    m.M f = ↑(m.real.M (re f)) + Complex.I * ↑(m.real.M (im f)) := by
  have he : incl (re f) + Complex.I • incl (im f) = f := Subtype.ext (split f.val)
  exact (congrArg m.M he.symm).trans (by rw [map_add,map_smul,eval,eval,smul_eq_mul])

theorem unique (hm : m.Right) {n : State S} (hn : n.Left) (f : algebra S) :
    m.M f = n.M f := by
  rw [reconstruct,reconstruct n,WAPMean.unique hm.real hn.real,WAPMean.unique hm.real hn.real]

/-- The real functions used for the two contents are exactly the real
subspace embedded in the complex algebra. -/
def lower (m : State S) (B : Set S) : ℝ :=
  sSup {r | ∃ f : weakAlgebra S, (∀ x, f.val x ≤ ind B x) ∧ m.M (incl f) = (r : ℂ)}

def upper (m : State S) (B : Set S) : ℝ :=
  sInf {r | ∃ f : weakAlgebra S, (∀ x, ind B x ≤ f.val x) ∧ m.M (incl f) = (r : ℂ)}

theorem lower_eq (m : State S) (B : Set S) : m.lower B = m.real.lower B := by
  simp only [lower,WAPMean.lower,eval,Complex.ofReal_inj]

theorem upper_eq (m : State S) (B : Set S) : m.upper B = m.real.upper B := by
  simp only [upper,WAPMean.upper,eval,Complex.ofReal_inj]

/-- Proposition 2.10 in terms of the complex algebra, for any of its
two-sided invariant states. -/
theorem bounds (hm : m.Invariant) (B : Set S) :
    0 ≤ m.lower B ∧ m.lower B ≤ dmp B ∧ dmp B ≤ m.upper B ∧ m.upper B ≤ 1 ∧
    m.upper B = 1 - m.lower Bᶜ := by
  rw [lower_eq,upper_eq,lower_eq]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := WAPMean.bounds hm.real B
  exact ⟨h₁,h₂,h₃,h₄,WAPMean.complement hm.real B⟩

theorem indicator (hm : m.Invariant) {B : Set S} (hB : Weak (embed (ind B))) :
    m.M ⟨embed (ind B),hB⟩ = ↑(dmp B) := by
  rw [WAPMean.indicator hm.real (embedded.mp hB)]
  exact m.eval ⟨_,embedded.mp hB⟩

def from_mean (p : Mean S) : State S where
  M := (complexify p).M.comp (algebra S).toSubalgebra.toSubmodule.subtype
  normed := (complexify p).normed
  positive f h := (complexify p).positive f.val h

theorem invariant_of_mean {p : Mean S} (hp : WAPInvariant p) : (from_mean p).Invariant := by
  constructor
  · intro s f
    obtain ⟨hr,hi⟩ := parts.mp (show Weak f.val from f.prop)
    exact Complex.ext (hp _ hr s).1 (hp _ hi s).1
  · intro s f
    obtain ⟨hr,hi⟩ := parts.mp (show Weak f.val from f.prop)
    exact Complex.ext (hp _ hr s).2 (hp _ hi s).2

theorem ryll_nardzewski (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Countable G] : ∃ m : State G, m.Invariant ∧
      ∀ n : State G, n.Left → ∀ f, m.M f = n.M f := by
  obtain ⟨p,hp⟩ := Ryll.invariant_mean G
  have hm := invariant_of_mean hp
  exact ⟨from_mean p,hm,fun _ hn => unique hm.2 hn⟩

end State
end Szemeredi.Amenable.ComplexWAP
