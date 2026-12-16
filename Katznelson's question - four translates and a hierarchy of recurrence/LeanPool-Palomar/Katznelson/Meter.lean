module
public import Katznelson.Raw
public import Katznelson.ToCyclic

/-! The auxiliary group need only track the current axis modulo
one long period. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin
variable {m n r M P : ℕ} {κ : ℝ} {O : Outer m κ} {I : Inner O n}
    {W : Type} [AddCommGroup W]

structure Meter (O : Outer m κ) (w : Fin n → W) (r : ℕ) where
  value : ℕ → W → ℝ
  step : ∀ (p : Axis n r) k x,
    Tracks O.S.P O.S.ν (value k x) (value k (x+p.delta w)) (current (some p.lead) k)
  nz : ∀ p : Axis n r, p.delta w ≠ 0

variable {w : Fin n → W}
    {F : Reducer (Fin P) I.core.s I.core.tol} {H : Rows n M F.s}

def Linked {s : ℕ} (H : Rows n M s) (w : Fin n → W) (r : ℕ)
    (x y : H.V × W) (a : Move n) : Prop :=
  H.Step x.1 y.1 a ∧ match a with
    | none => y.2 = x.2
    | some i => ∃ p : Axis n r, i = p.lead ∧ y.2 = x.2 + p.delta w


theorem make_layers (A : Meter O w r) {z : H.Seed P} {B L : ℕ}
    (hb : 0 < B) (hslow : 1/(B:ℝ) ≤ speed O.top.tol) (hL : 8 ≤ F.tol*L)
    (hz : H.Guide z (I.D+n*B) (L+8*(n*B)) I.T.ν) :
    Nonempty (Layers I (Linked H w r)) := by
  obtain ⟨g,hg⟩ := hz
  refine ⟨⟨fun x => H.level z B I.D L x.1,fun _ => by unfold Rows.level; positivity,
    fun _ => H.level_high hb,fun _ _ _ h => (H.level_step _ _ _ h.1 hb).trans hslow,
    fun k x i => if i.val < k then g i x.1 else 0,fun k x => A.value k x.2,
    fun k x => Rows.raw F H z k x.1,?_,?_,?_⟩⟩
  · intro x y a h k _ hx hy i
    refine ⟨0,?_⟩
    by_cases hi : i.val < k
    case neg => simpa [hi,early] using I.T.hn.le
    have ht : (i.val:ℝ)+1 ≤ k := by exact_mod_cast hi
    have hx' : (i.val:ℝ) < H.level z B I.D L x.1 := by linarith [(abs_lt.mp hx).1]
    have hy' : (i.val:ℝ) < H.level z B I.D L y.1 := by linarith [(abs_lt.mp hy).1]
    simpa [hi,early] using hg i x.1 y.1 (lead a i)
      ⟨H.earlier hb hx',H.earlier hb hy',H.step_letter h.1 i⟩

  · rintro x y a ⟨_,h⟩ k _
    cases a with
    | some i =>
      obtain ⟨p,rfl,hy⟩ := h
      rw [hy]
      exact A.step _ _ _
    | none =>
      refine ⟨0,?_⟩
      rw [show y.2 = x.2 from h]
      simpa [current,lead] using O.S.hn.le
  intro x y a h k _ hx hy
  exact Rows.raw_ok F H z hb hL I.core.pos h.1 k hx hy


theorem make_board [NeZero n] {s : ℕ} (V : Rows n M s) (A : Meter O w r)
    [Finite (V.V × W)] (hc : IsAddCyclic (V.V × W)) (hm : 2 ≤ Nat.card (V.V × W))
    (L : Layers I (Linked V w r)) : Nonempty (Board m n r κ) := by
  refine ⟨⟨Fin M,inferInstance,V.D,V.add,W,inferInstance,inferInstance,hm,hc,
    V.push,w,L.output,?_,?_,A.nz⟩⟩
  · intro l x u hu
    have h : Linked V w r x (x+(u,0)) none := by
      refine ⟨⟨l,fun j hj => ?_⟩,add_zero x.2⟩
      have h₁ := hu j (by simpa using hj)
      change x.1 j = x.1 j + u j
      rw [h₁,add_zero]
    simpa [mult] using L.output_ok h
  intro p x
  have h : Linked V w r x (x+(V.push p.lead,p.delta w)) (some p.lead) :=
    ⟨rfl,p,rfl,rfl⟩
  simpa [mult] using L.output_ok h

structure Hardware (O : Outer m κ) (n M s r : ℕ) where
  V : Rows n M s
  W : Type
  add : AddCommGroup W
  w : Fin n → W
  meter : Meter O w r
  finite : Finite (V.V × W)
  cyc : IsAddCyclic (V.V × W)
  big : 2 ≤ Nat.card (V.V × W)

attribute [instance] Hardware.add Hardware.finite

def Supply (O : Outer m κ) : Prop :=
  ∃ r M₀ : ℕ, ∀ n M s : ℕ, 0 < n → M₀ ≤ M → 3*n ≤ M → 2 ≤ s →
    Nonempty (Hardware O n M s r)


theorem of_supply {m : ℕ} (hm : 2 ≤ m) (hs : ∀ κ : ℝ, ∀ O : Outer m κ, Supply O) :
    Available m := by
  intro κ hk
  obtain ⟨O⟩ := outer_exists hm hk
  obtain ⟨r,M₀,hh⟩ := hs κ O
  refine ⟨r,fun n hn => ?_⟩
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨I⟩ := inner_exists O n
  have hsp := speed_pos O.top.pos
  obtain ⟨B,hB⟩ := exists_nat_gt (1/speed O.top.tol)
  have hb : (0:ℝ) < B := lt_trans (by positivity) hB
  have hslow : 1/(B:ℝ) ≤ speed O.top.tol :=
    (div_le_iff₀ hb).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hsp).mp hB).le)
  obtain ⟨P,hP,hg⟩ := Rows.guided n (I.D+n*B) I.T.hn
  let : NeZero P := ⟨hP.ne'⟩
  obtain ⟨F⟩ := reducer (Fin P) I.core.order I.core.pos
  obtain ⟨L,hL⟩ := exists_nat_gt (8/F.tol)
  have hl : 8 ≤ F.tol*L := by rw [mul_comm]; exact ((div_lt_iff₀ F.pos).mp hL).le
  obtain ⟨M,hM,hnM,hz⟩ := hg (L+8*(n*B)) M₀
  obtain ⟨A⟩ := hh n M F.s hn hM hnM F.order
  obtain ⟨z,hz'⟩ := hz F.s A.V
  obtain ⟨U⟩ := make_layers (I := I) (F := F) A.meter (by exact_mod_cast hb) hslow hl hz'
  exact make_board A.V A.meter A.cyc A.big U

end Katznelson.FiniteRotation
end
