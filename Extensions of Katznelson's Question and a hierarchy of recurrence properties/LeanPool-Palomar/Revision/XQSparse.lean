module
public import Revision.XQLead

/-! A stream whose finite sums can multiply a finite set of nonzero speeds without collisions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

theorem positive_sum {a : Stream' ℤ} {k : ℤ} (h : Hindman.FS a k)
    (ha : ∀ j, 0 < a.get j) : 0 < k := by
  induction h with
  | head a => exact ha 0
  | of_tail a n _ ih => exact ih fun j => ha (j+1)
  | cons a n _ ih => exact add_pos (ha 0) (ih fun j => ha (j+1))

theorem sparse {I : Type} [Fintype I] {u : I → ℤ} (hu : Injective u) (hn : ∀ i, u i ≠ 0) :
    ∃ a : Stream' ℤ, (∀ k, Hindman.FS a k → 0 < k) ∧
      ∀ D : Finset ℤ, (∀ k ∈ D, Hindman.FS a k) →
      Injective (fun v : I × ↥D => u v.1 * v.2.val) := by
  classical
  let M := ∑ i, (u i).natAbs
  have hm (i : I) : (u i).natAbs ≤ M := Finset.single_le_sum (f:=fun j => (u j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let B : ℤ := ↑(M+M+2 : ℕ)
  have hb : B.natAbs = M+M+2 := Int.natAbs_natCast _
  refine ⟨digits B,fun k hk => positive_sum hk fun j => pow_pos (by unfold B; omega) j,?_⟩
  intro D hd
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  change u i * k.val = u j * l.val at h
  have h' := Int.natAbs_sub_le (u i) (u j)
  have he : i = j := hu (digit_compare (B:=B) (by omega)
    (by have := hm i; omega) (by have := hm j; omega)
    (by have := hm i; have := hm j; omega) (hn i) (hn j) (hd _ k.property) (hd _ l.property) h)
  subst j
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (hn i) h))


end Katznelson.Progression
end
