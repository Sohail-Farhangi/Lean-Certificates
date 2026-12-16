module
public import Katznelson.Statements

/-! The three specific compact parameter spaces. Position i in the Lean
word is position i+1 in the manuscript. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Filter Topology Set Function TopologicalSpace

def spot (j : ℕ) : Profile := fun i => decide (i+1 = j)
def finiteProfiles (n : ℕ) : Set Profile := range (fun i : Fin (n+1) => spot i.val)
def limitProfiles : Set Profile := range spot

theorem spot_inj : Injective spot := by
  intro j k he
  cases j with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      have h := congrFun he k
      simp [spot] at h
  | succ j =>
    have h := congrFun he j
    simpa [spot] using h

theorem spot_limit : Tendsto spot atTop (𝓝 (spot 0)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (j+1)] with i hi
  simp [spot,hi.ne]

theorem limit_closed : IsClosed limitProfiles := by
  have he : insert (spot 0) (range spot) = limitProfiles :=
    insert_eq_of_mem (mem_range_self 0)
  rw [← he]
  exact spot_limit.isCompact_insert_range.isClosed

def finEq (n : ℕ) : Fin (n+1) ≃ finiteProfiles n :=
  Equiv.ofInjective _ (spot_inj.comp Fin.val_injective)

def limEq : ℕ ≃ limitProfiles := Equiv.ofInjective _ spot_inj

theorem limEq_tendsto : Tendsto limEq atTop (𝓝 (limEq 0)) :=
  tendsto_subtype_rng.mpr spot_limit

theorem uncountable_profiles : ¬ Countable Profile := by
  intro hc
  obtain ⟨f,hf⟩ := exists_surjective_nat Profile
  obtain ⟨n,he⟩ := hf (fun i => !f i i)
  have h := congrFun he n
  change f n n = !f n n at h
  cases hh : f n n <;> simp [hh] at h

/-- An explicit Cantor upper bound for every second-countable Hausdorff space. -/
theorem embeds_profiles (Y : Type) [TopologicalSpace Y] [T1Space Y]
    [SecondCountableTopology Y] : Nonempty (Y ↪ Profile) := by
  classical
  obtain ⟨b,hb,_,hb'⟩ := exists_countable_basis Y
  let c := b ∪ {univ}
  have hc : c.Countable := hb.union (countable_singleton _)
  obtain ⟨f,hf⟩ := hc.exists_eq_range ⟨univ,Or.inr rfl⟩
  refine ⟨⟨fun y n => decide (y ∈ f n),?_⟩⟩
  intro x y he
  by_contra hne
  obtain ⟨B,hb,hx,hy⟩ := hb'.exists_subset_of_mem_open
    (show x ∈ ({y}ᶜ : Set Y) from hne) isOpen_compl_singleton
  obtain ⟨j,rfl⟩ := show B ∈ range f by rw [← hf]; exact Or.inl hb
  have hy' : y ∉ f j := fun h => hy h (mem_singleton y)
  have hh := congrFun he j
  simp [hx,hy'] at hh

end Katznelson
end
