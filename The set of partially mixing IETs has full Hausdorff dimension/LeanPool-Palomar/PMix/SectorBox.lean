module

public import PMix.SectorGrid

/-! # It suffices to study one orientation of a box -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
variable {X Γ L : Type*} {g : Γ → X → X} {d : ℕ} [Field L]


theorem Axis.neg (A : Axis L g) (a : L) (x : X) :
    A.shift (-a) (A.shift a x) = x := by rw [← A.add,add_neg_cancel,A.zero]

theorem Axis.commutes_neg (A : Axis L g) (hm : Moves g) {a : L} {v : Equiv.Perm X}
    (h : Commutes g d (A.shift a) v) : Commutes g d (A.shift (-a)) v := by
  intro x
  have he := (A.act (-a)).push hm (h (A.shift (-a) x))
  rw [A.neg,← A.add,neg_add_cancel,A.zero] at he
  exact back he

def box (H V : Axis L g) (a b : L) : Equiv.Perm X :=
  (((H.shift (-a)).trans (V.shift (-b))).trans (H.shift a)).trans (V.shift b)

theorem box_act (H V : Axis L g) (hm : Moves g) (a b : L) : Acts g (box H V a b) :=
  (((H.act _).trans (V.act _) hm).trans (H.act _) hm).trans (V.act _) hm

theorem box_comm (H V : Axis L g) (a b : L)
    (h : ∀ x, box H V a b x ∈ cluster (patches g d) x) :
    Commutes g d (H.shift a) (V.shift b) := by
  intro x
  simpa only [box,Equiv.trans_apply,H.neg,V.neg] using h (H.shift a (V.shift b x))

variable [LinearOrder L] [IsStrictOrderedRing L] {ε : L}

theorem Axis.both_signs (A : Axis L g) (hm : Moves g) {v : Equiv.Perm X}
    (h : ∀ a, 0 < a → a < ε → Commutes g d (A.shift a) v) (a : L) (ha : |a| < ε) :
    Commutes g d (A.shift a) v := by
  rcases lt_trichotomy a 0 with hn|rfl|hp
  · rw [← neg_neg a]
    exact A.commutes_neg hm (h _ (neg_pos.mpr hn) (by rwa [abs_of_neg hn] at ha))
  · intro x
    rw [A.zero,A.zero]
    exact root_mem _ _
  exact h _ hp (by rwa [abs_of_pos hp] at ha)

def gridOfBoxes [Archimedean L] (H V : Axis L g) (hm : Moves g) (he : 0 < ε)
    (h : ∀ a b, 0 < a → a < ε → 0 < b → b < ε →
      ∀ x, box H V a b x ∈ cluster (patches g d) x) : Grid L g d :=
  gridOfSmall H V hm he fun a b ha hb ↦ H.both_signs hm (fun s h₁ h₂ ↦
    (V.both_signs hm (fun t h₃ h₄ ↦ (box_comm H V s t (h s t h₁ h₂ h₃ h₄)).swap)
      b hb).swap) a ha

end PMix.Sectors
