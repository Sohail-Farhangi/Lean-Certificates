module

public import IET.ExtractionSimple
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Dynamics.Ergodic.Function

/-!
# Finite filtrations of measurable rational families

We work with actual subspaces of a fixed ambient vector space. Two
subfamilies may agree only almost everywhere. A rank is assigned by
ergodicity, never by choosing a typical point once and for all families.
-/

@[expose] public section
noncomputable section

namespace IET.Flags

open Filter MeasureTheory Module

variable {X K A : Type*} [MeasurableSpace X] [Field K] [AddCommGroup A] [Module K A]
  {μ : Measure X} {S : X → X} {α : X → A → A} {ok : (X → Submodule K A) → Prop}
  {U V W : X → Submodule K A}

structure Stable (μ : Measure X) (S : X → X) (α : X → A → A)
    (ok : (X → Submodule K A) → Prop) (U : X → Submodule K A) : Prop where
  good : ok U
  moves : ∀ᵐ x ∂μ, α x '' (U x : Set A) = (U (S x) : Set A)

structure Piece (μ : Measure X) (S : X → X) (α : X → A → A)
    (ok : (X → Submodule K A) → Prop) (U V : X → Submodule K A) : Prop where
  lo : Stable μ S α ok U
  hi : Stable μ S α ok V
  le : U ≤ᵐ[μ] V
  ne : ¬ U =ᵐ[μ] V
  simple : ∀ W, Stable μ S α ok W → U ≤ᵐ[μ] W → W ≤ᵐ[μ] V → U =ᵐ[μ] W ∨ W =ᵐ[μ] V

def HasRanks (μ : Measure X) (S : X → X) (α : X → A → A)
    (ok : (X → Submodule K A) → Prop) :=
  ∀ U, Stable μ S α ok U → ∃ n : ℕ, ∀ᵐ x ∂μ, finrank K (U x) = n

theorem ranks_of_ergodic [IsProbabilityMeasure μ] (hS : Ergodic S μ)
    (hm : ∀ U, ok U → Measurable fun x => finrank K (U x))
    (ht : ∀ᵐ x ∂μ, ∀ U V : Submodule K A, α x '' (U : Set A) = (V : Set A) →
      finrank K U = finrank K V) : HasRanks μ S α ok := by
  intro U hu
  apply hS.ae_eq_const_of_ae_eq_comp₀ (hm U hu.good).nullMeasurable
  filter_upwards [ht,hu.moves] with x h hx
  exact (h _ _ hx).symm

variable [FiniteDimensional K A]

theorem rank_strict {a b : ℕ} (ha : ∀ᵐ x ∂μ, finrank K (U x) = a)
    (hb : ∀ᵐ x ∂μ, finrank K (V x) = b) (hle : U ≤ᵐ[μ] V) (hne : ¬ U =ᵐ[μ] V) :
    a < b := by
  by_contra! h
  apply hne
  filter_upwards [ha,hb,hle] with x hax hbx hx
  apply Submodule.eq_of_le_of_finrank_eq hx
  exact le_antisymm (Submodule.finrank_mono hx) (by rw [hax,hbx]; exact h)

theorem minimal_piece (hr : HasRanks μ S α ok)
    (hU : Stable μ S α ok U) (hV : Stable μ S α ok V)
    (hle : U ≤ᵐ[μ] V) (hne : ¬ U =ᵐ[μ] V) :
    ∃ W, Piece μ S α ok U W ∧ W ≤ᵐ[μ] V := by
  classical
  let P (n : ℕ) := ∃ W, Stable μ S α ok W ∧ U ≤ᵐ[μ] W ∧ ¬ U =ᵐ[μ] W ∧ W ≤ᵐ[μ] V ∧
    ∀ᵐ x ∂μ, finrank K (W x) = n
  obtain ⟨b,hb⟩ := hr V hV
  have hex : ∃ n, P n := ⟨b,V,hV,hle,hne,.refl _ _,hb⟩
  obtain ⟨W,hW,hUW,hne',hWV,hw⟩ := Nat.find_spec hex
  refine ⟨W,⟨hU,hW,hUW,hne',?_⟩,hWV⟩
  intro Z hZ hUZ hZW
  by_cases huz : U =ᵐ[μ] Z
  · exact .inl huz
  right
  by_contra hzw
  obtain ⟨c,hc⟩ := hr Z hZ
  have hlt := rank_strict hc hw hZW hzw
  exact Nat.find_min hex hlt ⟨Z,hZ,hUZ,huz,hZW.trans hWV,hc⟩

structure Flag (μ : Measure X) (S : X → X) (α : X → A → A)
    (ok : (X → Submodule K A) → Prop) (U V : X → Submodule K A) where
  size : ℕ
  stage : ℕ → X → Submodule K A
  start : stage 0 = U
  stop : stage size =ᵐ[μ] V
  piece : ∀ i < size, Piece μ S α ok (stage i) (stage (i+1))

theorem filtration (hr : HasRanks μ S α ok)
    (hU : Stable μ S α ok U) (hV : Stable μ S α ok V)
    (hle : U ≤ᵐ[μ] V) : Nonempty (Flag μ S α ok U V) := by
  classical
  obtain ⟨b,hb⟩ := hr V hV
  obtain ⟨a,ha⟩ := hr U hU
  suffices aux : ∀ d, b - a = d → Nonempty (Flag μ S α ok U V) from aux _ rfl
  intro d
  induction d using Nat.strong_induction_on generalizing a U with
  | h d ih =>
    intro hd
    by_cases he : U =ᵐ[μ] V
    · exact ⟨⟨0,fun _ => U,rfl,he,fun i hi => by omega⟩⟩
    obtain ⟨W,hp,hwv⟩ := minimal_piece hr hU hV hle he
    obtain ⟨c,hc⟩ := hr W hp.hi
    have hac := rank_strict ha hc hp.le hp.ne
    have hab := rank_strict ha hb hle he
    obtain ⟨f⟩ := ih (b-c) (by omega) hp.hi hwv c hc rfl
    refine ⟨⟨f.size+1,fun i => Nat.casesOn i U f.stage,rfl,f.stop,?_⟩⟩
    rintro (_|i) hi
    · change Piece μ S α ok U (f.stage 0)
      rw [f.start]
      exact hp
    · exact f.piece i (by omega)

end IET.Flags

end
