module
public import Szemeredi.ArrayWitness
public import Szemeredi.ArraySeeds

/-!
# Proper grids and their lower-dimensional faces

A node records at most one index in each part, and omits at least one
part. Downsets use equality of the indices that are present. Thus a
noncontaining node can intersect the selected node only below one of
the latter's immediate predecessors.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set MeasurableSpace ProbabilityTheory

namespace Szemeredi.Seeds

structure Shape (U J : Type*) where
  carrier : U → Set J
  dim : U → ℕ
  lower : (u : U) → Fin (dim u) → U
  outside : U → Set U
  subset : ∀ u i, carrier (lower u i) ⊆ carrier u
  mem : ∀ u i, lower u i ∈ outside u
  meet : ∀ u v, v ∈ outside u → ∃ i, carrier v ∩ carrier u ⊆ carrier (lower u i)

variable {U J : Type*} {X : J → Type*} [∀ j, MeasurableSpace (X j)]

def Shape.independent (S : Shape U J) {ρ : Measure (∀ j, X j)} [IsProbabilityMeasure ρ]
    (hρ : iIndep (Independent.factor X) ρ) : Faces ρ U where
  cut u := Independent.cut (S.carrier u)
  mp u := Independent.cut_mp hρ _
  field u := localField (Independent.factor X) (S.carrier u)
  le u := localField_le _ Independent.factor_le _
  dim := S.dim
  lower := S.lower
  outside := S.outside
  subset u i := iSup_le fun j => iSup_le fun hj =>
    le_localField (Independent.factor X) (S.subset u i hj)
  mem := S.mem
  fixed u := Independent.cut_fixed _
  omit_index u v hv := by
    obtain ⟨i,hi⟩ := S.meet u v hv
    exact ⟨i,fun _ hD y => Independent.section_meas hi y hD⟩

namespace Grid

abbrev Node (d : ℕ) := {u : Fin d → Option ℕ // ∃ i, u i = none}

variable {d : ℕ}

def below (v u : Node d) : Prop :=
  ∀ i n, v.val i = some n → u.val i = some n

theorem below_refl (u : Node d) : below u u := fun _ _ h => h

theorem below_trans {u v w : Node d} (h : below u v) (g : below v w) : below u w :=
  fun i n hn => g i n (h i n hn)

abbrev Active (u : Node d) := {i : Fin d // u.val i ≠ none}

def dim (u : Node d) : ℕ := Fintype.card (Active u)

def activeAt (u : Node d) : Fin (dim u) ≃ Active u := (Fintype.equivFin _).symm

def erase (u : Node d) (i : Fin d) : Node d :=
  ⟨fun j => if j = i then none else u.val j, i, by simp⟩

theorem erase_below (u : Node d) (i : Fin d) : below (erase u i) u := by
  intro j n hn
  by_cases h : j = i
  · simp [erase,h] at hn
  · simpa [erase,h] using hn

theorem not_below_erase (u : Node d) {i : Fin d} (hi : u.val i ≠ none) :
    ¬ below u (erase u i) := by
  obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp hi
  intro h
  have := h i n hn
  simp [erase] at this

theorem common_below {u v : Node d} (h : ¬ below u v) :
    ∃ i : Fin (dim u), ∀ w, below w v → below w u → below w (erase u (activeAt u i).val) := by
  unfold below at h
  push Not at h
  obtain ⟨j,n,hj,hv⟩ := h
  let a : Active u := ⟨j,by simp [hj]⟩
  refine ⟨(activeAt u).symm a, ?_⟩
  rw [Equiv.apply_symm_apply]
  intro w h₁ h₂ k t hkt
  by_cases he : k = j
  · subst k
    have ht := (h₂ j t hkt).symm.trans hj
    exact (hv ((h₁ j t hkt).trans ht)).elim
  · simpa [erase,a,he] using h₂ k t hkt

def proper (d : ℕ) : Shape (Node d) (Node d) where
  carrier u := {v | below v u}
  dim := dim
  lower u i := erase u (activeAt u i).val
  outside u := {v | ¬ below u v}
  subset u i _ h := below_trans h (erase_below u _)
  mem u i := not_below_erase _ (activeAt u i).prop
  meet _ _ h := by
    obtain ⟨i,hi⟩ := common_below h
    exact ⟨i,fun w hw => hi w hw.1 hw.2⟩

end Grid
end Szemeredi.Seeds
