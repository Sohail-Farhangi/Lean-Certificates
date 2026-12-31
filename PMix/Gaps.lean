module

public import PMix.RawPrefix
public import PMix.RawRadial

/-! # A countable prefix code for marked returns

At the reversal vertex fix two loops A and B, the cut being A | B.
Read the current B and then choose the first possible start of A B
at the same vertex. This sampling convention also works for overlapping
markers. The returned inverse branch is B E A; the final B belongs to
the next section coordinate.
-/
@[expose] public section
noncomputable section
open Matrix Set PMix.SectionMap
open scoped Matrix
namespace PMix.Rauzy

instance : Countable Side := by
  refine Function.Injective.countable (f := fun s ↦ match s with | Side.top => true | .bottom => false) ?_
  rintro (_|_) (_|_) <;> simp

instance {α : Type*} [Countable α] : Countable (Arrow α) := by
  refine Function.Injective.countable (f := fun e : Arrow α ↦ (e.side,e.winner,e.loser)) ?_
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
  simpa using h

variable {k : ℕ} {r : Rows (Fin k)} {x : Fin k → ℝ}
  {A B v w : List (Arrow (Fin k))}

def segment (A B v : List (Arrow (Fin k))) := B ++ v ++ A

def marked (A B v : List (Arrow (Fin k))) := segment A B v ++ B

def FirstGap (r : Rows (Fin k)) (A B v : List (Arrow (Fin k))) : Prop :=
  Walk r v r ∧ ∀ w, Walk r w r → ∀ t, marked A B v = marked A B w ++ t → v.length ≤ w.length

abbrev Gaps (r : Rows (Fin k)) (A B : List (Arrow (Fin k))) :=
  {v : List (Arrow (Fin k)) // FirstGap r A B v}

theorem segment_walk (hA : Walk r A r) (hB : Walk r B r) (hv : Walk r v r) :
    Walk r (segment A B v) r := (hB.append hv).append hA

theorem marked_walk (hA : Walk r A r) (hB : Walk r B r) (hv : Walk r v r) :
    Walk r (marked A B v) r := (segment_walk hA hB hv).append hB

theorem marked_len (A B v : List (Arrow (Fin k))) :
    (marked A B v).length = B.length + v.length + A.length + B.length := by
  simp only [marked,segment,List.length_append]

theorem FirstGap.agree_le (hA : Walk r A r) (hB : Walk r B r)
    (hv : FirstGap r A B v) (hw : FirstGap r A B w)
    (hx : x ∈ raw (marked A B v)) (hy : x ∈ raw (marked A B w))
    (hl : (marked A B v).length ≤ (marked A B w).length) : v = w := by
  obtain ⟨t,ht,_⟩ := (marked_walk hA hB hv.1).raw_rest
    (marked_walk hA hB hw.1) hx hy hl
  have hle := hw.2 v hv.1 t ht
  have hm := congrArg List.length ht
  rw [List.length_append,marked_len,marked_len] at hm
  have hnil : t = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hnil,List.append_nil] at ht
  exact (List.append_cancel_left (List.append_cancel_right
    (List.append_cancel_right ht))).symm

theorem FirstGap.disjoint (hA : Walk r A r) (hB : Walk r B r)
    {i j : Gaps r A B} (h : i ≠ j) :
    Disjoint (raw (marked A B i.val)) (raw (marked A B j.val)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  apply h
  apply Subtype.ext
  rcases le_total (marked A B i.val).length (marked A B j.val).length with hl|hl
  · exact FirstGap.agree_le hA hB i.property j.property hz hz' hl
  · exact (FirstGap.agree_le hA hB j.property i.property hz' hz hl).symm

theorem Walk.after {p q : Rows (Fin k)} (h : Walk p v q) (g : Walk p (v ++ w) r) :
    Walk q w r := by
  induction h with
  | nil => exact g
  | cons he _ ih =>
    cases g with
    | cons hf hg =>
      obtain ⟨_,rfl⟩ := he.unique hf rfl
      exact ih hg

end PMix.Rauzy
