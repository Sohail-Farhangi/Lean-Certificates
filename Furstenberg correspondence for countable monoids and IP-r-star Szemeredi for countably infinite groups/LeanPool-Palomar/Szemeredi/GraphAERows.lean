module
public import Szemeredi.Actions

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical

namespace Szemeredi

/-! # Cross-commuting actions given modulo null sets

The group is countable, so one measurable conull domain suffices for
all group identities, all cross relations and their finite iterates.
The extension by the identity retains every cumulative correlation. -/

structure AECrossActions (k : ℕ) (G : Type*) [Group G] (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  T : Fin k → G → X → X
  one : ∀ i, ∀ᵐ x ∂μ, T i 1 x = x
  mul : ∀ i g h, ∀ᵐ x ∂μ, T i (g*h) x = T i g (T i h x)
  mp : ∀ i g, MeasurePreserving (T i g) μ μ
  cross : ∀ i j, i ≠ j → ∀ g h, ∀ᵐ x ∂μ, T i g (T j h x) = T j h (T i g x)

attribute [instance] AECrossActions.prob

namespace AECrossActions

variable {k : ℕ} {G X : Type*} [Group G] [MeasurableSpace X] (C : AECrossActions k G X)

def word (l : List (Fin k × G)) : X → X := l.foldr (fun a f => C.T a.1 a.2 ∘ f) id

theorem word_mp (l : List (Fin k × G)) : MeasurePreserving (C.word l) C.μ C.μ := by
  induction l with
  | nil => exact MeasurePreserving.id _
  | cons a l ih => exact (C.mp _ _).comp ih

theorem word_append (l : List (Fin k × G)) (i : Fin k) (g : G) (x : X) :
    C.word (l ++ [(i,g)]) x = C.word l (C.T i g x) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (C.T a.1 a.2) ih

def cumulative (j : Fin (k+1)) (g : G) :=
  C.word (((List.finRange k).filter (fun i => i.val < j.val)).map (fun i => (i,g)))

def corr (A : Set X) (g : G) := C.μ.real {x | ∀ j, C.cumulative j g x ∈ A}

def good (x : X) : Prop :=
  (∀ i, C.T i 1 x = x) ∧ (∀ i g h, C.T i (g*h) x = C.T i g (C.T i h x)) ∧
    ∀ i j g h, i ≠ j → C.T i g (C.T j h x) = C.T j h (C.T i g x)

variable [Countable G]

theorem good_ae : ∀ᵐ x ∂C.μ, C.good x := by
  refine (ae_all_iff.mpr C.one).and (Eventually.and ?_ ?_)
  · exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun g => ae_all_iff.mpr fun h => C.mul i g h
  · apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    refine ae_all_iff.mpr fun g => ae_all_iff.mpr fun h => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    · exact (C.cross i j e g h).mono fun _ hx _ => hx

theorem core :
    ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x ∂C.μ, x ∈ S) ∧
      (∀ x ∈ S, C.good x) ∧ ∀ i g x, x ∈ S → C.T i g x ∈ S := by
  obtain ⟨B,hB,hme,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp C.good_ae)
  let S := ⋂ l : List (Fin k × G), C.word l ⁻¹' Bᶜ
  have h : ∀ᵐ x ∂C.μ, x ∈ Bᶜ := by simpa [ae_iff] using hz
  refine ⟨S,MeasurableSet.iInter (fun l => hme.compl.preimage (C.word_mp l).measurable),?_,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun l => (C.word_mp l).quasiMeasurePreserving.ae h)] with x hx
    exact mem_iInter.mpr hx
  · intro x hx
    exact not_not.mp (fun hn => (mem_iInter.mp hx []) (hB hn))
  · intro i g x hx
    refine mem_iInter.mpr fun l => ?_
    rw [mem_preimage,← C.word_append]
    exact mem_iInter.mp hx (l ++ [(i,g)])

/-- There is a pointwise version on the original measurable space.
A single conull set works for every prefix and parameter. -/
theorem strictify :
    ∃ D : CrossActions k G X, D.μ = C.μ ∧
      (∀ᵐ x ∂C.μ, ∀ j g, D.cumulative j g x = C.cumulative j g x) ∧
      ∀ A, D.joint.corr A = C.corr A := by
  obtain ⟨S,hS,ha,hg,hs⟩ := C.core
  let T (i : Fin k) (g : G) (x : X) := if x ∈ S then C.T i g x else x
  have hin (i g x) (hx : x ∈ S) : T i g x = C.T i g x := ite_eq_left hx
  have hout (i g x) (hx : x ∉ S) : T i g x = x := ite_eq_right hx
  have hT (i g) : MeasurePreserving (T i g) C.μ C.μ := by
    have he : T i g =ᵐ[C.μ] C.T i g := ha.mono fun x hx => hin i g x hx
    exact ⟨(C.mp i g).measurable.ite hS measurable_id,
      (Measure.map_congr he).trans (C.mp i g).map_eq⟩
  have h1 (i x) : T i 1 x = x := by
    by_cases h : x ∈ S
    · exact (hin i 1 x h).trans ((hg x h).1 i)
    · exact hout _ _ _ h
  have hm (i g h x) : T i (g*h) x = T i g (T i h x) := by
    by_cases e : x ∈ S
    · rw [hin _ _ _ e,hin _ _ _ e,hin _ _ _ (hs _ _ _ e)]
      exact (hg _ e).2.1 _ _ _
    · rw [hout _ _ _ e,hout _ _ _ e,hout _ _ _ e]
  have hc (i j) (hij : i ≠ j) (g h x) : T i g (T j h x) = T j h (T i g x) := by
    by_cases e : x ∈ S
    · rw [hin _ _ _ e,hin _ _ _ (hs _ _ _ e),hin _ _ _ e,hin _ _ _ (hs _ _ _ e)]
      exact (hg _ e).2.2 _ _ _ _ hij
    · simp only [hout _ _ _ e]
  let D : CrossActions k G X := ⟨C.μ,C.prob,T,h1,hm,hT,hc⟩
  have ht (g : G) (x : X) (hx : x ∈ S) (l : List (Fin k)) :
      D.combine l (fun _ => g) x = C.word (l.map (fun i => (i,g))) x ∧
      D.combine l (fun _ => g) x ∈ S := by
    induction l with
    | nil => exact ⟨rfl,hx⟩
    | cons i l ih =>
      change T i g (D.combine l (fun _ => g) x) =
        C.T i g (C.word (l.map (fun i => (i,g))) x) ∧
          T i g (D.combine l (fun _ => g) x) ∈ S
      rw [hin _ _ _ ih.2]
      exact ⟨congrArg _ ih.1,hs _ _ _ ih.2⟩
  have he : ∀ᵐ x ∂C.μ, ∀ j g, D.cumulative j g x = C.cumulative j g x :=
    ha.mono fun x hx j g => (ht g x hx _).1
  refine ⟨D,rfl,he,fun A => funext fun g => ?_⟩
  rw [CrossActions.joint_corr]
  apply measureReal_congr
  filter_upwards [he] with x h
  exact propext (forall_congr' fun j => by rw [h j g])

end AECrossActions
end Szemeredi
