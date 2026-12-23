module
public import Witness.Core
/-! Set-polynomials using disjoint finite differences. The parameter s
lists forbidden indices, so no global tail reindexing is needed. -/
@[expose] public section
namespace Witness
open Finset
abbrev Block := Finset ℕ
abbrev MapB (G : Type) := Block → G

variable {G : Type} [AddCommGroup G]
def jump (D : Block) (p : MapB G) : MapB G := fun E => p (D ∪ E) - p E

def Deg (s : Block) : ℕ → MapB G → Prop
  | 0, p => ∀ E, Disjoint E s → p E = p ∅
  | d+1, p => ∀ D, Disjoint D s → Deg (s ∪ D) d (jump D p)

namespace Deg
variable {s t : Block} {d e : ℕ} {p q : MapB G}

theorem const (x : G) : Deg s d (fun _ => x) := by
  induction d generalizing s x with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ _ => ih _

theorem congr (h : Deg s d p) (eq : ∀ E, Disjoint E s → p E = q E) : Deg s d q := by
  induction d generalizing p q s with
  | zero =>
    intro E hE
    rw [← eq E hE, ← eq ∅ (by simp), h E hE]
  | succ d ih =>
    intro D hD
    refine ih (h D hD) ?_
    intro E hE
    have hd := (disjoint_union_right.mp hE).1
    simp only [jump, eq E hd, eq (D ∪ E) (disjoint_union_left.mpr ⟨hD, hd⟩)]

theorem tail (h : Deg s d p) (ht : s ⊆ t) : Deg t d p := by
  induction d generalizing s t p with
  | zero => exact fun E hE => h E (hE.mono_right ht)
  | succ d ih =>
    exact fun D hD => ih (h D (hD.mono_right ht)) (union_subset_union ht (Subset.refl _))

theorem add (h : Deg s d p) (k : Deg s d q) : Deg s d (p + q) := by
  induction d generalizing p q s with
  | zero =>
    intro E hE
    simp only [Pi.add_apply, h E hE, k E hE]
  | succ d ih =>
    intro D hD
    refine (ih (h D hD) (k D hD)).congr ?_
    intro E _
    simp only [jump, Pi.add_apply]
    abel

theorem sub (h : Deg s d p) (k : Deg s d q) : Deg s d (p - q) := by
  induction d generalizing p q s with
  | zero =>
    intro E hE
    simp only [Pi.sub_apply, h E hE, k E hE]
  | succ d ih =>
    intro D hD
    refine (ih (h D hD) (k D hD)).congr ?_
    intro E _
    simp only [jump, Pi.sub_apply]
    abel

theorem raise (h : Deg s d p) : Deg s (d+1) p := by
  induction d generalizing s p with
  | zero =>
    intro D hD
    refine (Deg.const (0 : G)).congr ?_
    intro E hE
    have hd := (disjoint_union_right.mp hE).1
    simp [jump, h E hd, h (D ∪ E) (disjoint_union_left.mpr ⟨hD, hd⟩)]
  | succ d ih => exact fun D hD => ih (h D hD)

theorem mono (h : Deg s d p) (he : d ≤ e) : Deg s e p := by
  induction he with
  | refl => exact h
  | step _ ih => exact ih.raise

theorem translate (h : Deg s d p) {D : Block} (hD : Disjoint D s) :
    Deg (s ∪ D) d (fun E => p (D ∪ E)) := by
  cases d with
  | zero =>
    intro E hE
    have hd := (disjoint_union_right.mp hE).1
    dsimp only
    rw [union_empty, h (D ∪ E) (disjoint_union_left.mpr ⟨hD, hd⟩), h D hD]
  | succ d =>
    refine ((h D hD).raise.add (h.tail (subset_union_left))).congr ?_
    intro E _
    exact sub_add_cancel _ _

theorem map {H : Type} [AddCommGroup H] (h : Deg s d p) (f : G →+ H) :
    Deg s d (fun E => f (p E)) := by
  induction d generalizing s p with
  | zero => exact fun E hE => congrArg f (h E hE)
  | succ d ih =>
    intro D hD
    refine (ih (h D hD)).congr ?_
    intro E _
    exact map_sub _ _ _

end Deg
end Witness
