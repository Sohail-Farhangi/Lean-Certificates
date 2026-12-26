module

public import IET.SplitEncodedMoves
public import IET.SplitEncodedRegular

/-! # Selecting an equivariant normalized vector -/

@[expose] public section
noncomputable section
namespace IET.Split.Object

open Module IET.Extraction IET.Extraction.Regular

variable {X K E A ι κ : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Countable ι]
  {J : Regular X K} {R : X → Object K E A ι κ}

theorem Good.select (h : Good J R) :
    ∃ a : X → A, J.Vec a ∧ (∀ x, (R x).Valid → a x ∈ (R x).D ∧ (R x).ℓ (a x) = 1) ∧
      ∀ x y, (R x).Valid → ∀ (σ : K ≃+* K) (τ : E ≃+* E), Moves (R x) (R y) σ τ →
        ∀ i, τ ((R x).obs i (a x)) = (R y).obs i (a y) := by
  classical
  have : Nonempty (Trial ι κ) := ⟨⟨{[]},⟨[],by simp⟩,none⟩⟩
  obtain ⟨T,hT⟩ := exists_surjective_nat (Trial ι κ)
  let P (x : X) (n : ℕ) := (R x).Works (T n) ∨ ¬∃ k, (R x).Works (T k)
  have hp (x) : ∃ n, P x n := by
    by_cases h : ∃ n, (R x).Works (T n)
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,.inl hn⟩
    · exact ⟨0,.inr h⟩
  let k (x : X) := Nat.find (hp x)
  have hm (n : ℕ) : MeasurableSet {x | P x n} := by
    have he : {x | P x n} = {x | (R x).Works (T n)} ∪
        (⋃ i, {x | (R x).Works (T i)})ᶜ := by ext x; simp [P]
    rw [he]
    exact (h.codes _).1.union (MeasurableSet.iUnion fun _ => (h.codes _).1).compl
  have hk (n) : MeasurableSet {x | k x = n} := by
    have he : {x | k x = n} = {x | P x n} ∩ ⋂ i, ⋂ (_ : i < n), {x | P x i}ᶜ := by
      ext x
      simp [k,Nat.find_eq_iff]
    rw [he]
    exact (hm n).inter (MeasurableSet.iInter (fun i => MeasurableSet.iInter
      (fun _ => (hm i).compl)))
  have hw (x) (hx : (R x).Valid) : (R x).Works (T (k x)) := by
    obtain ⟨t,ht⟩ := hx.possible
    obtain ⟨n,rfl⟩ := hT t
    exact (Nat.find_spec (hp x)).resolve_right (fun hh => hh ⟨n,ht⟩)
  choose g hg hg' using fun n => (h.codes (T n)).2
  let b (n) (x : X) := ((R x).word (T n) none)⁻¹ • g n x
  have hb (n) : J.Vec (b n) := by
    have he : (fun x => (R x).word (T n) none) = (fun x => (R x).ℓ (g n x)) :=
      funext fun x => (hg' n x).2.1
    have hr : J.reg (fun x => (R x).word (T n) none) := by
      rw [he]
      exact (h.level.apply (hg n)) (LinearMap.id)
    exact (hg n).smul (J.inv hr)
  refine ⟨fun x => b (k x) x,?_,?_,?_⟩
  · intro φ
    exact h.glues _ (fun n => hb n φ) _ hk (fun x => ⟨k x,rfl⟩)
      (fun n x hn => congrArg (fun m => φ (b m x)) (show k x = n from hn))
  · intro x hx
    have ha := hg' (k x) x
    refine ⟨(R x).D.smul_mem _ ha.1,?_⟩
    change (R x).ℓ (_ • g _ x) = 1
    have he : (R x).word (T (k x)) none = (R x).ℓ (g (k x) x) := ha.2.1
    rw [map_smul,smul_eq_mul,← he,inv_mul_cancel₀ (hw x hx).2]
  intro x y hx σ τ ht i
  have he (n) : P x n ↔ P y n := by
    simp only [P,ht.works]
  have hk' : k y = k x := by
    exact le_antisymm (Nat.find_min' (hp y) ((he _).mp (Nat.find_spec (hp x))))
      (Nat.find_min' (hp x) ((he _).mpr (Nat.find_spec (hp y))))
  change τ ((R x).obs i (b (k x) x)) = (R y).obs i (b (k y) y)
  rw [hk']
  unfold b
  rw [map_smul ((R x).obs i),map_smul ((R y).obs i),Algebra.smul_def,Algebra.smul_def,map_mul,ht.base,
    ht.value _ (hw x hx) (hg' _ _) (hg' _ _) i,ht.word,Function.comp_apply,map_inv₀]

end IET.Split.Object
end
