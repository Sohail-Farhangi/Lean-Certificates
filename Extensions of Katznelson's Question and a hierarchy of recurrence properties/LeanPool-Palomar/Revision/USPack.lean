module
public import Revision.USWords

/-! Reindexing preserves the class and cannot send a member properly inside itself. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {K : Type} [Group K] [TopologicalSpace K] {A : Register}

structure Pack (A : Register) (K : Type) [Group K] [TopologicalSpace K] where
  H : Subgroup (Array A K)
  closed : IsClosed (H : Set (Array A K))
  diag : Diagonal H
  steady : Steady A (H : Set (Array A K))

namespace Pack
variable (P : Pack A K)

def pre (f : A.Row ≃+ A.Row) : Pack A K where
  H := P.H.comap (show Array A K →* Array A K from
    { toFun := fun x => x ∘ f.symm
      map_one' := rfl
      map_mul' := fun _ _ => rfl })
  closed := P.closed.preimage (show Continuous (fun x : Array A K => x ∘ f.symm)
    from continuous_pi fun _ => continuous_apply _)
  diag := fun k => P.diag k
  steady a x hx := by
    have h := P.steady (f a) (x ∘ f.symm) hx
    have he : shift A a x ∘ f.symm = shift A (f a) (x ∘ f.symm) := by
      ext1; simp [shift]
    exact show shift A a x ∘ f.symm ∈ P.H from he.symm ▸ h

theorem pre_mem (f : A.Row ≃+ A.Row) (x : Array A K) :
    x ∈ (P.pre f).H ↔ x ∘ f.symm ∈ P.H := Iff.rfl

theorem pre_image (f : A.Row ≃+ A.Row) :
    ((P.pre f).H : Set (Array A K)) = (fun x : Array A K => x ∘ f) '' (P.H : Set _) := by
  ext x
  rw [SetLike.mem_coe,pre_mem]
  constructor
  · intro hx; exact ⟨_,hx,by ext1; simp⟩
  rintro ⟨y,hy,rfl⟩
  simpa [Function.comp_def] using hy

theorem pre_le (Q : Pack A K) (f : A.Row ≃+ A.Row) :
    (P.pre f).H ≤ (Q.pre f).H ↔ P.H ≤ Q.H := by
  constructor
  · intro h x hx
    have ht : x ∘ f ∘ f.symm = x := by ext1; simp
    have hx' : x ∘ f ∈ (P.pre f).H := (P.pre_mem f _).mpr (by rw [Function.comp_assoc,ht]; exact hx)
    have hh := (Q.pre_mem f _).mp (h hx')
    rw [← ht]; exact hh
  intro h x hx
  exact h (show x ∘ f.symm ∈ P.H from hx)

variable [CompactSpace K] [T2Space K]
theorem onto (hK : NormalNSS K) (f : A.Row ≃+ A.Row)
    (h : (P.pre f).H ≤ P.H) : P.H ≤ (P.pre f).H := by
  let S : ℕ → Pack A K := Nat.rec P (fun _ Q => Q.pre f)
  have hle (n : ℕ) : (S (n+1)).H ≤ (S n).H := by
    induction n with
    | zero => exact h
    | succ n ih => exact ((S (n+1)).pre_le (S n) f).mpr ih
  obtain ⟨n,hn⟩ := stabilize hK (fun n => (S n).H) (fun n => (S n).closed)
    (fun n => (S n).diag) (fun n => (S n).steady) (antitone_nat_of_succ_le hle)
  change (S n).H ≤ (S (n+1)).H at hn
  induction n with
  | zero => exact hn
  | succ n ih => exact ih (((S n).pre_le (S (n+1)) f).mp hn)

end Pack

end Stability

end RegisterAction

end Katznelson.Lifting
end
