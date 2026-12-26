module

public import IET.SplitCoordinates
public import IET.ExtractionMeasurableDenominator

/-! # Canonical rational sections via simultaneous denominators

An object consists of a K-subspace D, an ordinary K-valued normalizing
functional, and a finite list of observables with values in a rationally
generated field K(Y) inside E. On a trial list of monomials we ask for
a common denominator for every vector of D. The denominator problem is
linear, and then so is the problem of encoding the normalized section.
-/

@[expose] public section
noncomputable section
namespace IET.Split

open Module IET.Extraction IET.Extraction.Regular

variable {K E A ι κ : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup A] [Module K A]

structure Object (K E A ι κ : Type*) [Field K] [Field E] [Algebra K E]
    [AddCommGroup A] [Module K A] where
  Y : ι → E
  D : Submodule K A
  ℓ : A →ₗ[K] K
  obs : κ → A →ₗ[K] E

namespace Object

variable (R : Object K E A ι κ) (s : Finset (List ι))

abbrev eval := monMap K R.Y s

def den : Submodule K (s → K) where
  carrier := {d | ∀ a ∈ R.D, ∀ i, R.eval s d * R.obs i a ∈ LinearMap.range (R.eval s)}
  zero_mem' := fun _ _ _ => by rw [map_zero,zero_mul]; exact zero_mem _
  add_mem' := fun hu hv a ha i => by
    rw [map_add,add_mul]
    exact add_mem (hu a ha i) (hv a ha i)
  smul_mem' := fun r _ hu a ha i => by
    rw [map_smul,smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hu a ha i)

abbrev Code (κ : Type*) (s : Finset (List ι)) := Option (κ × s)

def row (i : κ) : (Code κ s → K) →ₗ[K] (s → K) where
  toFun b j := b (some (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def graph (d : s → K) : Submodule K (A × (Code κ s → K)) where
  carrier := {w | w.1 ∈ R.D ∧ w.2 none = R.ℓ w.1 ∧
    ∀ i, R.eval s (row s i w.2) = R.eval s d * R.obs i w.1}
  zero_mem' := ⟨R.D.zero_mem,(map_zero _).symm,fun i => by
    change R.eval s (row s i 0) = R.eval s d * R.obs i 0
    rw [map_zero,map_zero,map_zero,mul_zero]⟩
  add_mem' := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ ⟨ha,he,ht⟩ ⟨ha',he',ht'⟩
    refine ⟨R.D.add_mem ha ha',?_,fun i => ?_⟩
    · exact (congrArg₂ (· + ·) he he').trans (map_add R.ℓ a a').symm
    · change R.eval s (row s i (b+b')) = R.eval s d * R.obs i (a+a')
      rw [map_add,map_add,map_add,mul_add]
      exact congrArg₂ (· + ·) (ht i) (ht' i)
  smul_mem' := by
    rintro c ⟨a,b⟩ ⟨ha,he,ht⟩
    refine ⟨R.D.smul_mem c ha,?_,fun i => ?_⟩
    · exact (congrArg (c • ·) he).trans (map_smul R.ℓ c a).symm
    · change R.eval s (row s i (c • b)) = R.eval s d * R.obs i (c • a)
      rw [map_smul,map_smul,map_smul,mul_smul_comm]
      exact congrArg (c • ·) (ht i)

def words (d : s → K) : Submodule K (Code κ s → K) :=
  (R.graph s d).map (LinearMap.snd K A _)

structure Valid : Prop where
  rational : ∀ a ∈ R.D, ∀ i, R.obs i a ∈ IntermediateField.adjoin K (Set.range R.Y)
  live : ∃ a ∈ R.D, R.ℓ a ≠ 0

variable {R s}

theorem graph_available {d : s → K} (hd : d ∈ R.den s) {a : A} (ha : a ∈ R.D) :
    ∃ b, (a,b) ∈ R.graph s d := by
  choose q hq using hd a ha
  exact ⟨fun i => i.elim (R.ℓ a) (fun j => q j.1 j.2),ha,rfl,hq⟩

variable [Fintype κ] [DecidableEq κ] [DecidableEq ι]

abbrev Trial (ι κ : Type*) := Σ s : Finset (List ι), s × Code κ s

def denom (R : Object K E A ι κ) (t : Trial ι κ) : (t.1 → K) :=
  selected (R.den t.1) t.2.1

def word (R : Object K E A ι κ) (t : Trial ι κ) : (Code κ t.1 → K) :=
  selected (R.words t.1 (R.denom t)) t.2.2

def Works (R : Object K E A ι κ) (t : Trial ι κ) : Prop :=
  R.eval t.1 (R.denom t) ≠ 0 ∧ R.word t none ≠ 0

theorem Valid.possible [FiniteDimensional K A] (h : R.Valid) :
    ∃ t : Trial ι κ, R.Works t := by
  let e := finBasis K R.D
  obtain ⟨s,d,hn,hd⟩ := common_denominator K R.Y
    (fun (j : Fin (finrank K R.D) × κ) => R.obs j.2 (e j.1))
    (fun j => h.rational _ (e j.1).property j.2)
  have hden : d ∈ R.den s := by
    intro a ha i
    let v : R.D := ⟨a,ha⟩
    change R.eval s d * R.obs i (R.D.subtype v) ∈ LinearMap.range (R.eval s)
    rw [← e.sum_repr v,map_sum,map_sum,Finset.mul_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul,map_smul,mul_smul_comm]
    exact Submodule.smul_mem _ _ (hd (j,i))
  obtain ⟨j,hj⟩ := selected_detect (R.eval s) hden hn
  obtain ⟨a,ha,he⟩ := h.live
  obtain ⟨b,hb⟩ := graph_available (selected_mem (R.den s) j) ha
  have hm : b ∈ R.words s (selected (R.den s) j) := ⟨(a,b),hb,rfl⟩
  have hne : b none ≠ 0 := fun hz => he (hb.2.1.symm.trans hz)
  obtain ⟨k,hk⟩ := selected_detect (LinearMap.proj none) hm hne
  exact ⟨⟨s,j,k⟩,hj,hk⟩

end Object
end IET.Split
end
