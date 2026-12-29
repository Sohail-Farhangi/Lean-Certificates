module
public import Covers.Loom

/-! Compactness, uniqueness given a tail and the finite substitution maps. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Loom
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

variable (S : Loom)

instance inhabited : Nonempty S.Space := by
  let K := fun n : ℕ => ⋂ j < n, S.link j
  have hc : ∀ n, IsClosed (K n) :=
    fun n => isClosed_iInter fun j => isClosed_iInter fun _ => S.link_closed j
  have ha : Antitone K := fun _ _ h _ hx =>
    Set.mem_iInter₂.mpr fun j hj => Set.mem_iInter₂.mp hx j (lt_of_lt_of_le hj h)
  let x : S.Row := Classical.arbitrary _
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun i j => ⟨max i j,ha (le_max_left _ _),ha (le_max_right _ _)⟩)
    (fun n => ⟨S.fold n x,Set.mem_iInter₂.mpr fun _ h => S.before h x⟩)
    (fun n => (hc n).isCompact) hc
  exact ⟨⟨y,Set.mem_iInter.mpr fun j => Set.mem_iInter₂.mp (Set.mem_iInter.mp hy (j+1)) j
    (Nat.lt_succ_self j)⟩⟩

abbrev inp (x : S.Space) := x.val.1
abbrev st (x : S.Space) := x.val.2

theorem eqn (x : S.Space) (t : ℕ) :
    S.st x t = S.step t (S.inp x t) (S.st x (t+1)) :=
  Set.mem_iInter.mp x.property t

theorem coincide {x y : S.Space} (ha : S.inp x = S.inp y) {n : ℕ}
    (hb : ∀ j ≥ n, S.st x j = S.st y j) : x = y := by
  have h (k j : ℕ) (hj : n ≤ j+k) : S.st x j = S.st y j := by
    induction k generalizing j with
    | zero => exact hb j (by omega)
    | succ k ih => rw [S.eqn x j,S.eqn y j,ha,ih (j+1) (by omega)]
  exact Subtype.ext (Prod.ext ha (funext fun j => h n j (by omega)))

def FiniteAt (n : ℕ) (a : Deck) : Prop := ∀ j ≥ n, a j = 0

def act (n : ℕ) (a : Deck) (ha : FiniteAt n a) (x : S.Space) : S.Space :=
  ⟨S.fold n (a + S.inp x, S.st x),Set.mem_iInter.mpr fun j => by
    by_cases h : j < n
    · exact S.before h _
    change (S.fold n _).2 j = S.step j ((a+S.inp x) j) ((S.fold n _).2 (j+1))
    rw [S.after (not_lt.mp h),S.after (by omega : n ≤ j+1),Pi.add_apply,ha j (not_lt.mp h),
      zero_add]
    exact S.eqn x j⟩

@[simp] theorem act_inp {n a ha} (x : S.Space) :
    S.inp (S.act n a ha x) = a + S.inp x := rfl
theorem act_st {n a ha} (x : S.Space) {j : ℕ} (hj : n ≤ j) :
    S.st (S.act n a ha x) j = S.st x j := S.after hj _

end Katznelson.Eleven.Loom
end
