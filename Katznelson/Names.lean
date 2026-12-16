module
public import Katznelson.Binary
public import Katznelson.Boundary

/-! The graph of the (not necessarily continuous) two-name map. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Set Function MeasureTheory TopologicalSpace

variable {X : Type} [TopologicalSpace X] (T : System X) (V : Set X)
open Classical in
def name (x : X) : Bits := fun i => decide (T i x ∈ V)

theorem name_eq (x : X) (i : ℤ) : name T V x i = true ↔ T i x ∈ V := by
  simp [name]

theorem name_shift (j : ℤ) (x : X) : name T V (T j x) = σ j (name T V x) := by
  funext i
  change name T V (T j x) i = name T V x (i+j)
  simp [name,T.add]

def hull := closure (range (fun x => (x,name T V x)))

theorem hull_invariant : (T.prod σ).Invariant (hull T V) := by
  intro j
  apply MapsTo.closure _ ((T.prod σ).cont j)
  rintro _ ⟨x,rfl⟩
  exact ⟨T j x,Prod.ext rfl (name_shift _ _ _ _)⟩

variable {T V}

theorem local_match {z : X × Bits} (h : z ∈ hull T V) {U : Set X}
    (ho : IsOpen U) (hz : z.1 ∈ U) (F : Finset ℤ) :
    ∃ x ∈ U, ∀ i ∈ F, name T V x i = z.2 i := by
  let C (i : ℤ) := {y : Bits | y i = z.2 i}
  have hc (i : ℤ) : IsOpen (C i) :=
    IsOpen.preimage (f := fun y : Bits => y i) (continuous_apply i) (isOpen_discrete {z.2 i})
  have hg : IsOpen (⋂ i : F, C i.val) := isOpen_iInter_of_finite (fun i => hc i.val)
  obtain ⟨_,⟨hx,hy⟩,x,rfl⟩ := mem_closure_iff.mp h _ (ho.prod hg)
    ⟨hz,mem_iInter.mpr (fun _ => rfl)⟩
  exact ⟨x,hx,fun i hi => mem_iInter.mp hy ⟨i,hi⟩⟩

theorem hull_true {z : X × Bits} (h : z ∈ hull T V) (ho : IsOpen V)
    {i : ℤ} (hi : T i z.1 ∈ V) : z.2 i = true := by
  obtain ⟨x,hx,hy⟩ := local_match h (ho.preimage (T.cont i)) hi {i}
  exact (hy i (by simp)).symm.trans ((name_eq _ _ _ _).mpr hx)

theorem hull_false {z : X × Bits} (h : z ∈ hull T V)
    {i : ℤ} (hi : T i z.1 ∉ closure V) : z.2 i ≠ true := by
  obtain ⟨x,hx,hy⟩ := local_match h (isClosed_closure.isOpen_compl.preimage (T.cont i)) hi {i}
  exact fun he => hx (subset_closure ((name_eq _ _ _ _).mp ((hy i (by simp)).trans he)))

theorem hull_no_pair {z : X × Bits} (h : z ∈ hull T V)
    {R : Set ℕ} (hr : ¬ T.Returns R V) {n : ℕ} (hn : n ∈ R) (hp : 0 < n)
    (hz : z.2 0 = true) : z.2 n ≠ true := by
  intro he
  obtain ⟨x,_,hy⟩ := local_match h isOpen_univ (mem_univ _) {0,(n:ℤ)}
  have hx := (name_eq _ _ _ _).mp ((hy 0 (by simp)).trans hz)
  rw [T.zero] at hx
  exact hr ⟨n,hn,hp,x,hx,(name_eq _ _ _ _).mp ((hy n (by simp)).trans he)⟩

theorem hull_cover {z : X × Bits} (h : z ∈ hull T V)
    {F : Finset ℤ} (hc : ∀ x, ∃ i ∈ F, T i x ∈ V) :
    ∃ i ∈ F, z.2 i = true := by
  obtain ⟨x,_,hy⟩ := local_match h isOpen_univ (mem_univ _) F
  obtain ⟨i,hi,hx⟩ := hc x
  exact ⟨i,hi,(hy i hi).symm.trans ((name_eq _ _ _ _).mpr hx)⟩

end Katznelson
end
