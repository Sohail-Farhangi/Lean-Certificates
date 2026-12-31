module

public import PCoeff.Reducible

/-! # Irreducible orders have different terminal labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}


theorem perm_prefix (hp : p.Valid) (ht : p.top = A++V) (hb : p.bottom = B++W)
    (hh : ∀ i, i ∈ V ↔ i ∈ W) : A.Perm B := by
  have hn := hp.1
  have hm := hp.2.1
  rw [ht] at hn
  rw [hb] at hm
  refine (List.perm_ext_iff_of_nodup (List.nodup_append'.mp hn).1
    (List.nodup_append'.mp hm).1).mpr fun i ↦ ?_
  obtain ⟨h₁,h₂⟩ := hp.2.2 i
  rw [ht] at h₁
  rw [hb] at h₂
  exact ⟨fun h ↦ (List.mem_append.mp h₂).resolve_right
      (fun h' ↦ hn.disjoint h ((hh _).mpr h')),
    fun h ↦ (List.mem_append.mp h₁).resolve_right
      (fun h' ↦ hm.disjoint h ((hh _).mp h'))⟩

theorem ends_exist [NeZero k] (hp : p.Valid) :
    ∃ a b : Fin k, ∃ A B, p.top = A++[a] ∧ p.bottom = B++[b] := by
  have hu : ∀ l : List (Fin k), 0 ∈ l → ∃ A a, l = A++[a] := by
    intro l hl
    cases l using List.reverseRecOn with
    | nil => contradiction
    | append_singleton v a => exact ⟨v,a,rfl⟩
  obtain ⟨A,a,ht⟩ := hu _ (hp.2.2 0).1
  obtain ⟨B,b,hb⟩ := hu _ (hp.2.2 0).2
  exact ⟨a,b,A,B,ht,hb⟩

theorem different (hk : 2 ≤ k) (hp : p.Valid) (hs : ¬split p)
    (ht : p.top = A++[a]) (hb : p.bottom = B++[b]) : a ≠ b := by
  rintro rfl
  refine hs ⟨A,B,[a],[a],ht,hb,?_,by simp,by simp,perm_prefix hp ht hb
    (fun _ ↦ Iff.rfl)⟩
  rintro rfl
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have h : ∀ u, u = a := fun u ↦ by simpa [ht] using (hp.2.2 u).1
  exact (show i ≠ j from fun h ↦ by have := congrArg Fin.val h; simp [i,j] at this)
    ((h i).trans (h j).symm)

end Order

end PMix.Fixed
