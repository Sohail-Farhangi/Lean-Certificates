module
public import Katznelson.NilGeometry
public import Katznelson.DoubleLarge

@[expose] public section
noncomputable section
namespace Katznelson
open NilBohr NilSystems Arithmetic TopologicalReturnTimes Filter

theorem test_multiple {B : Set ℕ} (h : NilTest B) {i : ℕ} (hi : 0 < i) :
    {r : ℕ | i*r ∈ B} ∈ arithmeticFilter := by
  obtain ⟨m,hm,P,ε,hε,hsub⟩ := mem_arithmeticFilter.mp h.mem
  refine mem_arithmeticFilter.mpr ⟨m,hm,fun j => (P j).dilateInput i,ε,hε,?_⟩
  intro r hr
  refine hsub ⟨Nat.mul_pos hi hr.1,fun j => ?_⟩
  have hh := hr.2 j
  simpa only [SpecialGP.eval_dilateInput,Nat.cast_mul] using hh

theorem nil_progressions {R : Set ℕ} (h : NilBohrRecurrent R)
    {X : Type} [TopologicalSpace X] {T : X ≃ₜ X} (hT : IsNil X T)
    {x : X} {V : Set X} (hv : IsOpen V) (hx : x ∈ V) (k : ℕ) :
    {r : ℕ | r ∈ R ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k → T^[i*r] x ∈ V}.Infinite := by
  have hh : NilTest (returnTimes T x V) := ⟨X,_,T,hT,x,V,hv,hx,Set.Subset.rfl⟩
  let B := fun i : Fin k => {r : ℕ | (i.val+1)*r ∈ returnTimes T x V}
  have hb : (⋂ i : Fin k, B i) ∈ arithmeticFilter :=
    iInter_mem.mpr fun i => test_multiple hh (Nat.succ_pos i.val)
  apply (nil_infinite h hb).mono
  rintro r ⟨hr,hb'⟩
  refine ⟨hr,fun i hi hk => ?_⟩
  cases i with
  | zero => omega
  | succ i => exact (Set.mem_iInter.mp hb' ⟨i,hk⟩).2

end Katznelson
end
