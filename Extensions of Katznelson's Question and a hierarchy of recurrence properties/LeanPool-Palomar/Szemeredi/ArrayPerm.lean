module
public import Szemeredi.ArrayReservoir

/-! # Finite permutations and binary exchangeable arrays -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

def finiteSupport (σ : Equiv.Perm ℕ) : Prop := {n | σ n ≠ n}.Finite

theorem swap_finite (a b : ℕ) : finiteSupport (Equiv.swap a b) := by
  refine (finite_singleton b |>.insert a).subset ?_
  intro x hx
  by_contra h
  exact hx (Equiv.swap_apply_of_ne_of_ne
    (fun he => h (Or.inl he)) (fun he => h (Or.inr he)))

theorem finiteSupport.trans {σ τ : Equiv.Perm ℕ} (hs : finiteSupport σ)
    (ht : finiteSupport τ) : finiteSupport (σ.trans τ) := by
  refine (Set.Finite.union hs ht).subset ?_
  intro x hx
  by_cases h : σ x = x
  · exact Or.inr fun he => hx (by rw [Equiv.trans_apply, h, he])
  · exact Or.inl h

/-- A finite permutation fixes the specified indices K in an infinite
reservoir and places a finite family D inside that reservoir. -/
theorem move_finite {B K D : Set ℕ} (hB : B.Infinite) (hK : K.Finite)
    (hk : K ⊆ B) (hD : D.Finite) :
    ∃ σ : Equiv.Perm ℕ, finiteSupport σ ∧ (∀ k ∈ K, σ k = k) ∧ MapsTo σ D B := by
  induction D, hD using Set.Finite.induction_on with
  | empty =>
    exact ⟨Equiv.refl _, by simp [finiteSupport], fun _ _ => rfl, mapsTo_empty _ _⟩
  | @insert a D _ hD ih =>
    obtain ⟨σ,hs,hfix,hgo⟩ := ih
    by_cases h : σ a ∈ B
    · exact ⟨σ,hs,hfix,fun x hx => (mem_insert_iff.mp hx).elim
        (fun he => he.symm ▸ h) (fun hy => hgo hy)⟩
    obtain ⟨b,hb,hb'⟩ := hB.exists_notMem_finite (hK.union (hD.image σ))
    refine ⟨σ.trans (Equiv.swap (σ a) b), hs.trans (swap_finite _ _), ?_, ?_⟩
    · intro x hx
      rw [Equiv.trans_apply, hfix x hx, Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem (hk hx) h) (ne_of_mem_of_not_mem (Or.inl hx : x ∈ K ∪ σ '' D) hb')]
    · intro x hx
      rw [Equiv.trans_apply]
      rcases mem_insert_iff.mp hx with rfl | hd
      · rw [Equiv.swap_apply_left]; exact hb
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (hgo hd) h)
        (ne_of_mem_of_not_mem (Or.inr (mem_image_of_mem σ hd) : σ x ∈ K ∪ σ '' D) hb')]
      exact hgo hd

namespace Array

abbrev Cell (d : ℕ) := Fin d → ℕ
abbrev Addr (d : ℕ) := Cell d × ℕ
abbrev Bits (d : ℕ) (Ω : Type*) := Addr d → Set Ω

variable {Ω : Type*} {d : ℕ}

def rename (σ : Fin d → Equiv.Perm ℕ) (a : Addr d) : Addr d :=
  (fun i => σ i (a.1 i), a.2)

/-- All observations are on one probability space. A permutation in
each part acts on every bit. A partial-face observation may be copied
to every full cell extending that face. -/
def Exchangeable [MeasurableSpace Ω] (μ : Measure Ω) (A : Bits d Ω) : Prop :=
  ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
    ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ ∀ a, T ⁻¹' A a = A (rename σ a)

def allowed (B : Set ℕ) (x : Cell d) : Set (Addr d) :=
  {a | ∀ i, a.1 i ∈ insert (x i) B}

def missesIndex (x : Cell d) : Set (Addr d) := {a | ∃ i, a.1 i ≠ x i}

abbrev field (A : Bits d Ω) (S : Set (Addr d)) : MeasurableSpace Ω :=
  generateFrom (A '' S)

abbrev node (A : Bits d Ω) (B : Set ℕ) (x : Cell d) :=
  field A (allowed B x)

abbrev parent (A : Bits d Ω) (B : Set ℕ) (x : Cell d) :=
  field A (allowed B x ∩ missesIndex x)

abbrev outside (A : Bits d Ω) (x : Cell d) := field A (missesIndex x)

theorem field_mono (A : Bits d Ω) {S U : Set (Addr d)} (hs : S ⊆ U) :
    field A S ≤ field A U :=
  generateFrom_mono (image_mono hs)

theorem field_le [m₀ : MeasurableSpace Ω] {A : Bits d Ω} (hA : ∀ a, MeasurableSet (A a))
    (S : Set (Addr d)) : field A S ≤ m₀ := by
  apply generateFrom_le
  rintro _ ⟨a,_,rfl⟩
  exact hA a

theorem bit_meas (A : Bits d Ω) {S : Set (Addr d)} {a : Addr d} (ha : a ∈ S) :
    MeasurableSet[field A S] (A a) :=
  measurableSet_generateFrom (mem_image_of_mem _ ha)

theorem node_le_outside (A : Bits d Ω) {B : Set ℕ} {x y : Cell d}
    (hx : ∀ i, x i ∉ B) (hy : y ≠ x) : node A B y ≤ outside A x := by
  apply field_mono
  intro a ha
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext hy)
  refine ⟨i, ?_⟩
  rcases mem_insert_iff.mp (ha i) with h | h
  · exact h.symm ▸ hi
  · exact ne_of_mem_of_not_mem h (hx i)

end Array
end Szemeredi.Seeds
