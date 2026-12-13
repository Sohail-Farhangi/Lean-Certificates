module

public import Szemeredi.NullIPPatterns
public import Szemeredi.Correspondence
public import Szemeredi.Idempotents

/-! # Zero density by repeated pair recurrence
A positive event admits a positive intersection with a positive power
of any prescribed shift. Each restriction preserves all earlier tests.
Using three such restrictions per pair of letters supplies both words
needed for the obstruction.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Szemeredi.NullIP

section Recurrence
variable {S ι : Type*} [Monoid S] {D : Set S}
  {μ : ProbabilityMeasure (hull D)}

/-- Pair recurrence for any prescribed hull shift. -/
theorem power_return (hi : Invariant μ) (g : S) {A : Set (hull D)}
    (ha : MeasurableSet A) (hp : 0 < (μ : Measure (hull D)).real A) :
    ∃ n : ℕ, 0 < n ∧
      0 < (μ : Measure (hull D)).real (A ∩ shift D (g^n) ⁻¹' A) := by
  let p := (μ : Measure (hull D)).real A
  have hp' : 0 < p := hp
  obtain ⟨N,hN⟩ := exists_nat_gt (p / p^2)
  have hn : 0 < N := by exact_mod_cast (show (0 : ℝ) < N from lt_trans (by positivity) hN)
  let E (i : Fin N) := shift D (g^i.val) ⁻¹' A
  have hm (i : Fin N) : MeasurableSet (E i) := ha.preimage (hi _).measurable
  have hd (i : Fin N) : (μ : Measure (hull D)).real (E i) = p :=
    (hi _).measureReal_preimage ha.nullMeasurableSet
  have hbound : p - 0 < (N : ℝ) * (p^2 - 0) := by
    rw [sub_zero,sub_zero]
    exact (div_lt_iff₀ (by positivity)).mp hN
  obtain ⟨i,j,hij,hle⟩ := largeIntersection E hm hd hn hbound
  have hle' : i.val ≤ j.val := (Fin.lt_def.mp hij).le
  let n := j.val-i.val
  let J := A ∩ shift D (g^n) ⁻¹' A
  have he : E i ∩ E j = shift D (g^i.val) ⁻¹' J := by
    ext C
    simp only [E,J,mem_inter_iff,mem_preimage,← shift_mul,← pow_add,n,Nat.sub_add_cancel hle']
  have hj : MeasurableSet J := ha.inter (ha.preimage (hi _).measurable)
  rw [he,(hi _).measureReal_preimage hj.nullMeasurableSet] at hle
  exact ⟨n,Nat.sub_pos_of_lt (Fin.lt_def.mp hij),hle⟩

def realized (u v w : S) (C : hull D) : Prop :=
  ∃ n m k : ℕ, 0 < n ∧ 0 < m ∧ 0 < k ∧ C.val (u^n * v^m) = true ∧ C.val (w^k) = true

theorem realize_finite [Countable S] (hi : Invariant μ)
    (hp : 0 < (μ : Measure (hull D)).real (hit D))
    (u v w : ι → S) (I : Finset ι) :
    ∃ A : Set (hull D), MeasurableSet A ∧ 0 < (μ : Measure (hull D)).real A ∧
      ∀ C ∈ A, C ∈ hit D ∧ ∀ i ∈ I, realized (u i) (v i) (w i) C := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨hit D,(hit_clopen D).isClosed.measurableSet,hp,fun _ hx => ⟨hx,by simp⟩⟩
  | @insert i I _ ih =>
    obtain ⟨A,ha,ha',hs⟩ := ih
    obtain ⟨n,hn,h₁⟩ := power_return hi (u i) ha ha'
    let A₁ := A ∩ shift D ((u i)^n) ⁻¹' A
    have ha₁ : MeasurableSet A₁ := ha.inter (ha.preimage (hi _).measurable)
    obtain ⟨m,hm,h₂⟩ := power_return hi (v i) ha₁ h₁
    let A₂ := A₁ ∩ shift D ((v i)^m) ⁻¹' A₁
    have ha₂ : MeasurableSet A₂ := ha₁.inter (ha₁.preimage (hi _).measurable)
    obtain ⟨k,hk,h₃⟩ := power_return hi (w i) ha₂ h₂
    refine ⟨_,ha₂.inter (ha₂.preimage (hi _).measurable),h₃,?_⟩
    intro C hC
    obtain ⟨he,hI⟩ := hs C hC.1.1.1
    refine ⟨he,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · refine ⟨n,m,k,hn,hm,hk,?_,?_⟩
      · have h := (hs _ hC.1.2.2).1
        change shift D ((u j)^n) (shift D ((v j)^m) C) ∈ hit D at h
        rw [← shift_mul] at h
        change C.val (1 * ((u j)^n * (v j)^m)) = true at h
        rwa [one_mul] at h
      · have h := (hs _ hC.2.1.1).1
        change C.val (1 * (w j)^k) = true at h
        rwa [one_mul] at h
    · exact hI _ hj'

/-- A necessary condition for positive density, applicable to countable monoids.
The multiplier is common to every member of the finite family. -/
theorem positive_patterns [Countable S] [Fintype ι] (hp : 0 < dmp D) (u v w : ι → S) :
    ∃ t : S, ∀ i, ∃ n m k : ℕ, 0 < n ∧ 0 < m ∧ 0 < k ∧
      (u i)^n * (v i)^m * t ∈ D ∧ (w i)^k * t ∈ D := by
  classical
  obtain ⟨ν,hi,hm,_⟩ := attaining D
  rw [← hm] at hp
  obtain ⟨A,_,hpA,hA⟩ := realize_finite hi hp u v w Finset.univ
  have hn : A.Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh,measureReal_empty] at hpA
    exact (lt_irrefl _ hpA)
  obtain ⟨C,hC⟩ := hn
  choose n m k hn hm hk hx hy using fun i => (hA C hC).2 i (Finset.mem_univ _)
  let X i := (u i)^(n i) * (v i)^(m i)
  let Y i := (w i)^(k i)
  let W := Finset.univ.image X ∪ Finset.univ.image Y
  have hW : ∀ g ∈ W, C.val g = true := by
    intro g hg
    rcases Finset.mem_union.mp hg with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hx i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hy i
  obtain ⟨t,ht⟩ := C.property W hW
  exact ⟨t,fun i => ⟨n i,m i,k i,hn i,hm i,hk i,
    ht (X i) (Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ i))),
    ht (Y i) (Finset.mem_union_right _ (Finset.mem_image_of_mem Y (Finset.mem_univ i)))⟩⟩

end Recurrence

local instance wordCountable : Countable F := inferInstanceAs (Countable (Quot _))

theorem zero : dmp B = 0 := by
  apply le_antisymm _ (dmp_nonneg B)
  by_contra! h
  obtain ⟨t,ht⟩ := positive_patterns (ι := Letter × Letter) h
    (fun p => letter p.1 ^ 2) (fun p => letter p.2 ^ 2)
    (fun p => letter p.1 * letter p.2)
  exact obstruction t fun a d => ht (a,d)

end Szemeredi.NullIP
