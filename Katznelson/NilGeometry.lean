module
public import Katznelson.MultipleHits
public import NilBohr.NilReturn

@[expose] public section
noncomputable section
namespace Katznelson
open NilBohr NilSystems Arithmetic TopologicalReturnTimes Filter

/-- A point test, without a minimality or connectedness assumption.
The set may be enlarged, in particular it need not be a return set itself. -/
def NilTest (B : Set ℕ) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (T : X ≃ₜ X), IsNil X T ∧
    ∃ (x : X) (V : Set X), IsOpen V ∧ x ∈ V ∧ returnTimes T x V ⊆ B

def NilReturns (R : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (T : X ≃ₜ X), IsNil X T →
    ∀ (x : X) (V : Set X), IsOpen V → x ∈ V →
      {r : ℕ | r ∈ R ∧ T^[r] x ∈ V}.Infinite

theorem NilTest.mem {B : Set ℕ} (h : NilTest B) : B ∈ arithmeticFilter := by
  obtain ⟨X,τ,T,hT,x,V,hV,hx,hs⟩ := h
  obtain ⟨m,hm,P,ε,hε,hh⟩ :=
    Components.returns Malcev.connected_return hT x V hV hx
  exact mem_arithmeticFilter.mpr ⟨m,hm,P,ε,hε,hh.trans hs⟩

theorem all_tails (b : ℕ) : {r : ℕ | b < r} ∈ arithmeticFilter := by
  let P : Fin 1 → SpecialGP := fun _ => .atom (1/((b+1:ℕ):ℝ)) 1 one_pos
  refine mem_arithmeticFilter.mpr ⟨1,one_pos,P,1/((b+1:ℕ):ℝ),by positivity,fun r hr => ?_⟩
  exact Nat.le_of_dvd hr.1 (Alweiss.multiple_of_short (Nat.succ_pos b) (hr.2 0))

theorem nil_hits {R B : Set ℕ} (h : NilBohrRecurrent R) (hb : B ∈ arithmeticFilter) :
    (R ∩ B).Nonempty := by
  obtain ⟨m,hm,P,ε,hε,hsub⟩ := mem_arithmeticFilter.mp hb
  obtain ⟨r,hr,hR,hh⟩ := h m hm P ε hε
  exact ⟨r,hR,hsub ⟨hr,hh⟩⟩

theorem nil_infinite {R B : Set ℕ} (h : NilBohrRecurrent R) (hb : B ∈ arithmeticFilter) :
    (R ∩ B).Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun b => ?_)
  obtain ⟨r,hr,hb',hg⟩ := nil_hits h (inter_mem hb (all_tails b))
  exact ⟨r,⟨hr,hb'⟩,hg⟩

theorem nil_geometric {R : Set ℕ} (h : NilBohrRecurrent R) : NilReturns R := by
  intro X τ T hT x V hv hx
  have ht : NilTest (returnTimes T x V) := ⟨X,τ,T,hT,x,V,hv,hx,Set.Subset.rfl⟩
  apply (nil_infinite h ht.mem).mono
  exact fun _ hr => ⟨hr.1,hr.2.2⟩

theorem nil_finite_list {R : Set ℕ} (h : NilBohrRecurrent R) {ι : Type} [Finite ι]
    (B : ι → Set ℕ) (hB : ∀ i, NilTest (B i)) :
    (R ∩ ⋂ i, B i).Infinite :=
  nil_infinite h (Filter.iInter_mem.mpr fun i => (hB i).mem)

end Katznelson
end
