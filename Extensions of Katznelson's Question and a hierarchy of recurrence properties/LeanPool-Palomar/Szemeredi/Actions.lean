module

public import Szemeredi.Systems

/-! # Joint actions and tuples of cross-commuting left actions -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Szemeredi

/-- Coordinates commute across different indices. No commutativity within a
single action is required. -/
structure CrossActions (k : ℕ) (G : Type*) [Group G] (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  T : Fin k → G → X → X
  one : ∀ i x, T i 1 x = x
  mul : ∀ i g h x, T i (g * h) x = T i g (T i h x)
  mp : ∀ i g, MeasurePreserving (T i g) μ μ
  cross : ∀ i j, i ≠ j → ∀ g h x, T i g (T j h x) = T j h (T i g x)

attribute [instance] CrossActions.prob

variable {k : ℕ} {G : Type*} [Group G] {X : Type*} [MeasurableSpace X]

namespace CrossActions
variable (C : CrossActions k G X)

/-- Apply the indicated coordinates in order of composition. -/
def combine (l : List (Fin k)) (a : Fin k → G) : X → X :=
  l.foldr (fun i f => C.T i (a i) ∘ f) id

@[simp] theorem combine_nil (a : Fin k → G) (x : X) : C.combine [] a x = x := rfl

@[simp] theorem combine_cons (i : Fin k) (l : List (Fin k)) (a : Fin k → G) (x : X) :
    C.combine (i :: l) a x = C.T i (a i) (C.combine l a x) := rfl

theorem combine_one (l : List (Fin k)) (x : X) : C.combine l 1 x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [combine_cons, Pi.one_apply, C.one, ih]

theorem combine_mp (l : List (Fin k)) (a : Fin k → G) :
    MeasurePreserving (C.combine l a) C.μ C.μ := by
  induction l with
  | nil => exact MeasurePreserving.id _
  | cons i l ih => exact (C.mp i (a i)).comp ih

private theorem combine_cross (i : Fin k) (g : G) (l : List (Fin k)) (h : i ∉ l)
    (a : Fin k → G) (x : X) :
    C.T i g (C.combine l a x) = C.combine l a (C.T i g x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hij : i ≠ j ∧ i ∉ l := by simpa using h
    rw [combine_cons, C.cross i j hij.1, ih hij.2, combine_cons]

theorem combine_mul (l : List (Fin k)) (h : l.Nodup) (a b : Fin k → G) (x : X) :
    C.combine l (a * b) x = C.combine l a (C.combine l b x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp h
    rw [combine_cons, Pi.mul_apply, C.mul, ih hnd, C.combine_cross i _ l hne,
      combine_cons, combine_cons]

/-- The joint action of the direct product. -/
def joint : PSystem k G X where
  μ := C.μ
  prob := C.prob
  T := C.combine (List.finRange k)
  one := C.combine_one _
  mul := C.combine_mul _ (List.nodup_finRange k)
  mp := C.combine_mp _

/-- Composition of the first j coordinates at parameter g. -/
def cumulative (j : Fin (k+1)) (g : G) : X → X :=
  C.combine ((List.finRange k).filter (fun i => i.val < j.val)) (fun _ => g)

theorem joint_prefix (j : Fin (k + 1)) (g : G) (x : X) :
    C.joint.T (prefixMap j g) x = C.cumulative j g x := by
  change C.combine (List.finRange k) _ x = _
  unfold cumulative
  induction List.finRange k with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : i.val < j.val
    · simp only [combine_cons, prefixMap, hi, ite_true, decide_true,
        List.filter_cons_of_pos, ih]
    · rw [List.filter_cons_of_neg (by simp [hi])]
      simp only [combine_cons, prefixMap, hi, ite_false, C.one, ih]

theorem joint_corr (A : Set X) (g : G) :
    C.joint.corr A g = C.μ.real {x | ∀ j : Fin (k+1), C.cumulative j g x ∈ A} := by
  simp only [PSystem.corr, PSystem.corner, joint_prefix]
  rfl

end CrossActions

namespace PSystem
variable (P : PSystem k G X)

def axis (i : Fin k) (g : G) : Fin k → G := fun j => if j = i then g else 1

/-- Restricting to coordinate subgroups gives a cross-commuting tuple. -/
def coordinates : CrossActions k G X where
  μ := P.μ
  prob := P.prob
  T := fun i g => P.T (axis i g)
  one := by
    intro i x
    have he : axis i (1 : G) = 1 := by ext; simp [axis]
    rw [he, P.one]
  mul := by
    intro i g h x
    have he : axis i (g * h) = axis i g * axis i h := by
      ext j
      by_cases hij : j = i <;> simp [axis, hij]
    rw [he, P.mul]
  mp := fun i g => P.mp (axis i g)
  cross := by
    intro i j hij g h x
    have he : axis i g * axis j h = axis j h * axis i g := by
      ext a
      by_cases hai : a = i
      · simp [axis, hai, hij]
      · simp [axis, hai]
    rw [← P.mul, ← P.mul, he]

private theorem combine_coordinates (l : List (Fin k)) (h : l.Nodup) (a : Fin k → G) (x : X) :
    P.coordinates.combine l a x = P.T (fun i => if i ∈ l then a i else 1) x := by
  induction l with
  | nil =>
    have he : (fun i => if i ∈ ([] : List (Fin k)) then a i else 1) = 1 := by
      ext; simp
    rw [he, P.one]
    rfl
  | cons i l ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp h
    rw [CrossActions.combine_cons, ih hnd]
    change P.T (axis i (a i)) (P.T _ x) = _
    rw [← P.mul]
    congr 1
    ext j
    by_cases hji : j = i <;> simp [axis, hji, hne]

theorem joint_coordinates (a : Fin k → G) (x : X) :
    P.coordinates.joint.T a x = P.T a x := by
  change P.coordinates.combine (List.finRange k) a x = _
  rw [P.combine_coordinates _ (List.nodup_finRange k)]
  simp [List.mem_finRange]


/-- Reverse the tuple of coordinate actions. -/
def reordered : PSystem k G X where
  μ := P.μ
  prob := P.prob
  T := fun a => P.T (a ∘ Fin.rev)
  one := P.one
  mul := fun a b => P.mul (a ∘ Fin.rev) (b ∘ Fin.rev)
  mp := fun a => P.mp (a ∘ Fin.rev)

private theorem suffix_identity (j : Fin (k+1)) (g : G) :
    prefixMap j g⁻¹ * (fun _ : Fin k => g) = prefixMap j.rev g ∘ Fin.rev := by
  funext i
  simp only [Pi.mul_apply, prefixMap, Function.comp_apply, Fin.val_rev]
  by_cases h : i.val < j.val
  · rw [ite_eq_left h, ite_eq_right (by omega), inv_mul_cancel]
  · rw [ite_eq_right h, ite_eq_left (by omega), one_mul]

theorem corr_reordered {A : Set X} (hA : MeasurableSet A) (g : G) :
    P.corr A g⁻¹ = P.reordered.corr A g := by
  have he : P.T (fun _ : Fin k => g) ⁻¹' P.corner A g⁻¹ = P.reordered.corner A g := by
    ext x
    change (∀ j, P.T (prefixMap j g⁻¹) (P.T (fun _ => g) x) ∈ A) ↔
      ∀ j, P.T (prefixMap j g ∘ Fin.rev) x ∈ A
    simp only [← P.mul, suffix_identity]
    exact ⟨fun h j => by simpa using h j.rev, fun h j => h j.rev⟩
  have hm := (P.mp (fun _ => g)).measureReal_preimage
    (P.measurableSet_corner hA g⁻¹).nullMeasurableSet
  rw [he] at hm
  exact hm.symm

/-- The direct-image convention from the abstract. -/
theorem direct_image_corr {A : Set X} (hA : MeasurableSet A) (g : G) :
    P.μ.real (⋂ j : Fin (k+1), P.T (prefixMap j g) '' A) = P.reordered.corr A g := by
  have he (j : Fin (k+1)) : P.T (prefixMap j g) '' A = P.T (prefixMap j g⁻¹) ⁻¹' A := by
    have hgi (a : G) : prefixMap j a⁻¹ * prefixMap j a = 1 := by
      ext i
      by_cases hij : i.val < j.val <;> simp [prefixMap, hij]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, ← P.mul, hgi, P.one]
      exact hy
    · intro hx
      refine ⟨P.T (prefixMap j g⁻¹) x, hx, ?_⟩
      have hinv := hgi g⁻¹
      rw [inv_inv] at hinv
      rw [← P.mul, hinv, P.one]
  simp_rw [he]
  rw [← P.corr_reordered hA, corr, corner, ofPred_forall]
  rfl

end PSystem
end Szemeredi
