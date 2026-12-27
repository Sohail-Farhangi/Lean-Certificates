module
public import Szemeredi.ArraySeparation
public import Szemeredi.ArraySynthesis

/-! # Local sampling for a jointly exchangeable observation and a replicated process -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {Ω : Type} {d k : ℕ} {B : Set ℕ} {x : Cell d}
  {I : Finset (Fin d)} {F : Bits d Ω}

def vary (x : Cell d) (e : I ≃ Fin k) (φ : ℕ ↪ ↥(Bᶜ : Set ℕ)) (t : Cell k) (j : Fin d) : ℕ :=
  if h : j ∈ I then φ (t (e ⟨j,h⟩)) else x j

theorem vary_fresh (hx : ∀ i, x i ∉ B) (e : I ≃ Fin k) (φ : ℕ ↪ ↥(Bᶜ : Set ℕ)) (t : Cell k) :
    ∀ i, vary x e φ t i ∉ B := by
  intro i
  unfold vary
  split
  · exact (φ _).prop
  · exact hx _

theorem vary_ne (x : Cell d) (e : I ≃ Fin k) (φ : ℕ ↪ ↥(Bᶜ : Set ℕ)) {t u : Cell k} (h : t ≠ u) :
    ∃ j ∈ I, vary x e φ t j ≠ vary x e φ u j := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
  refine ⟨(e.symm i).val,(e.symm i).prop,?_⟩
  simp only [vary,dite_eq_left (e.symm i).prop,e.apply_symm_apply]
  exact fun he => hi (φ.injective (Subtype.ext he))

def motion (x : Cell d) (e : I ≃ Fin k) (φ : ℕ ↪ ↥(Bᶜ : Set ℕ)) (t : Cell k) (j : Fin d) :=
  Equiv.swap (x j) (vary x e φ t j)

theorem motion_omits (hx : ∀ i, x i ∉ B) (e : I ≃ Fin k) (φ : ℕ ↪ ↥(Bᶜ : Set ℕ))
    (i : Fin k) {t u : Cell k} (h : ∀ j, j ≠ i → t j = u j)
    {a : Addr d} (ha : a ∈ block B x (I.erase (e.symm i).val)) :
    rename (motion x e φ t) a = rename (motion x e φ u) a := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases hi : j ∈ I
  · by_cases hji : e ⟨j,hi⟩ = i
    · have hj : j = (e.symm i).val := by rw [← hji,e.symm_apply_apply]
      have hb := (ha j).resolve_right fun p => (Finset.mem_erase.mp p.1).1 hj
      change Equiv.swap _ _ (a.1 j) = Equiv.swap _ _ (a.1 j)
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hb (hx j))
        (ne_of_mem_of_not_mem hb (vary_fresh hx e φ t j)),
        Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hb (hx j))
        (ne_of_mem_of_not_mem hb (vary_fresh hx e φ u j))]
    simp only [rename,motion,vary,dite_eq_left hi,h _ hji]
  simp only [rename,motion,vary,dite_eq_right hi]

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One replicated type of the exposed process. A copy at a different
index tuple lies in the exterior field. Permutations also act on F. -/
structure Copies (μ : Measure Ω) (F : Bits d Ω) (I : Finset (Fin d))
    (m p : Cell d → MeasurableSpace Ω) where
  le : ∀ x, m x ≤ m₀
  parent : ∀ x, p x ≤ m x
  exterior : Cell d → MeasurableSpace Ω
  bound : ∀ x, exterior x ≤ m₀
  other : ∀ x y, (∃ i ∈ I, y i ≠ x i) → m y ≤ exterior x
  relative : ∀ x, RelativeTo μ (m x) (exterior x) (p x)
  swap : ∀ x y, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ (m x).comap T = m y ∧
    (p x).comap T = p y ∧ ∀ a, T ⁻¹' F a = F (rename (fun j => Equiv.swap (x j) (y j)) a)

variable {m p : Cell d → MeasurableSpace Ω}

theorem Copies.local (C : Copies μ F I m p) (hB : Bᶜ.Infinite)
    (hx : ∀ i, x i ∉ B) (hF : ∀ a, MeasurableSet (F a))
    (hp : p x ≤ strict F B x I) : RelativeTo μ (m x) (strict F B x I) (p x) := by
  let e := Fintype.equivFin I
  by_cases h : Fintype.card I = 0
  · have he : strict F B x I = ⊥ := by
      have := Fintype.card_eq_zero_iff.mp h
      exact le_antisymm (iSup_le fun i => isEmptyElim i) bot_le
    rw [le_antisymm hp (he.le.trans bot_le)]
    exact fun _ _ => EventuallyEq.rfl
  let φ := Set.Infinite.natEmbedding _ hB
  let y := vary x e φ
  choose T ht hm hpar hf using fun t => C.swap x (y t)
  let H : Replicated μ (Fintype.card I) :=
    { T := T
      mp := ht
      node := m x
      parent := p x
      node_le := C.le _
      parent_le := C.parent _
      outside := fun t => C.exterior (y t)
      outside_le := fun t => C.bound _
      other_le := fun t u h => (hm u).le.trans (C.other _ _ (vary_ne x e φ h))
      relative := fun t => by rw [hm,hpar]; exact C.relative _ }
  let R := fun i => scope F B x (I.erase (e.symm i).val)
  have ho : OmitsField H R := by
    intro i t u hu
    apply equal_preimages
    intro a ha
    change T t ⁻¹' F a = T u ⁻¹' F a
    rw [hf,hf]
    exact congrArg _ (motion_omits hx e φ i hu ha)
  have he : strict F B x I = ⨆ i, R i := by
    apply le_antisymm
    · refine iSup_le fun i => le_iSup_of_le (e i) ?_
      simp [R]
    · exact iSup_le fun i => le_iSup (fun j : I => scope F B x (I.erase j.val)) (e.symm i)
  rw [he] at hp ⊢
  exact local_sampling H R h (fun _ => field_le hF _) ho hp

end Szemeredi.Seeds.Array
