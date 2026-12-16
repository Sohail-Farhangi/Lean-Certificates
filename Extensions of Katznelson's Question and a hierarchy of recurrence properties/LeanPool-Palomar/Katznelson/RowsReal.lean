module
public import Katznelson.Mix

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M P p : ℕ}

abbrev Shift (n : ℕ) := Fin n → ℤ
abbrev Col (n : ℕ) := Fin n → ℝ
abbrev Row (n : ℕ) := Col n × Col n
abbrev V (n M : ℕ) := Fin M → Row n
abbrev Rates (n : ℕ) := Fin n → ℝ

def bounded (U : ℕ) (d : Shift n) := ∀ j, |d j| ≤ U

def offset (d : Shift n) (x : Col n) : Col n := fun i => x i + d i

/-- The phase at axis i is advanced by each main move on a later axis. -/
def advance (s : Rates n) (d : Shift n) (i : Fin n) :=
  ∑ j, if i < j then d j * s i else 0

def change (s : Rates n) (d : Shift n) (v : Row n) : Row n :=
  (offset d v.1, fun i => v.2 i + advance s d i)

def near (p : ℕ) (v w : Row n) (δ : ℝ) :=
  ∀ i, Aligned p (v.1 i) (w.1 i) δ ∧ Aligned 1 (v.2 i) (w.2 i) δ

namespace near
variable {x y z : Row n} {δ ε : ℝ}

theorem symm (h : near p x y δ) : near p y x δ :=
  fun i => ⟨(h i).1.symm,(h i).2.symm⟩

theorem trans (h : near p x y δ) (g : near p y z ε) : near p x z (δ+ε) :=
  fun i => ⟨(h i).1.trans (g i).1,(h i).2.trans (g i).2⟩

theorem mono (h : near p x y δ) (he : δ ≤ ε) : near p x y ε :=
  fun i => ⟨(h i).1.mono he,(h i).2.mono he⟩

theorem push (h : near p x y δ) (s : Rates n) (d : Shift n) :
    near p (change s d x) (change s d y) δ :=
  fun i => ⟨(h i).1.add _,(h i).2.add _⟩

end near

theorem undo (s : Rates n) (d : Shift n) (v : Row n) :
    change s (-d) (change s d v) = v := by
  have h (i) : advance s (-d) i = -advance s d i := by
    simp [advance,← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  ext i <;> simp [change,offset,h]

/-- A relaxed move may also make one arbitrary whole-row reset.
X and Y are arbitrary real lifts; p is the X period. -/
def Move (s : Rates n) (v w : V n M) (d : Shift n) :=
  bounded 1 d ∧ ∃ r : Fin M, ∀ l, l ≠ r →
    near (M^2) (w l) (change s d (v l)) (1/(M:ℝ)^4)

theorem reverse {s : Rates n} {v w : V n M} {d : Shift n} (h : Move s v w d) :
    Move s w v (-d) := by
  obtain ⟨hd,r,hr⟩ := h
  refine ⟨fun j => by simpa using hd j,r,fun l hl => ?_⟩
  have hh := ((hr l hl).push s (-d)).symm
  rwa [undo] at hh

end Katznelson.FiniteRotation.Table
end
