module
public import Katznelson.Greedy

/-! Uniformly few coordinate changes suffice for any given torus test. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]

def supported (A : ι → Type) [∀ i, AddCommGroup (A i)] (T : Finset ι) :
    AddSubgroup (∀ i, A i) where
  carrier := {x | ∀ i ∉ T, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  neg_mem' := by
    intro x hx i hi
    rw [Pi.neg_apply,hx i hi,neg_zero]

theorem supported_mono (A : ι → Type) [∀ i, AddCommGroup (A i)] :
    Monotone (supported A) :=
  fun _ _ h _ hx i hi => hx i (fun he => hi (h he))

/-- A uniform version of the finite-rotation reset bound. The same
set T of axes works simultaneously for all vectors v. -/
theorem adjust (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∀ {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, AddCommGroup (A i)]
      (γ : (∀ i, A i) →+ Target d), ∃ T : Finset ι, T.card ≤ L ∧
        ∀ v, ∃ w ∈ supported A T, ‖γ (v-w)‖ < η := by
  classical
  let δ := η / (2*d+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L,c,hc⟩ := small_cells d hδ
  refine ⟨L,?_⟩
  intro ι _ A _ γ
  let G (T : Finset ι) := (supported A T).map γ
  obtain ⟨T,hT,ht⟩ := greedy c hc G (fun _ _ h => AddSubgroup.map_mono (supported_mono A h))
  refine ⟨T,hT,fun v => ?_⟩
  let u (i : ι) := γ (Pi.single i (v i))
  have hu (i : ι) : u i ∈ G {i} := by
    refine AddSubgroup.mem_map.mpr ⟨Pi.single i (v i),?_,rfl⟩
    intro j hj
    exact Pi.single_eq_of_ne (by simpa using hj) _
  obtain ⟨y,hy,he⟩ := round_sum hδ u
    (fun i n => ht i _ ((G {i}).zsmul_mem (hu i) n))
  obtain ⟨w,hw,rfl⟩ := AddSubgroup.mem_map.mp hy
  refine ⟨w,hw,?_⟩
  unfold u at he
  rw [← map_sum,univ_sum_single] at he
  rw [map_sub]
  apply he.trans_lt
  have hmul : δ * (2*d+1) = η := div_mul_cancel₀ _ (by positivity)
  linarith

end Katznelson.FiniteRotation
end
