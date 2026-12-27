module
public import Revision.XAGap
public import Revision.XAClose
public import Revision.XABalance

/-! Every top difference acts by translation on the polynomial orbit closure: compact pigeonholing and transfer of multiplicity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] {u v : Transform A B} {d : ℕ} {p : A → B}

variable [CompactSpace B]
def Divided (A : Type) [AddCommGroup A] := ∀ a : A, ∀ m : ℕ, 0 < m → ∃ b : A, m • b = a

omit [AddCommGroup B] [IsTopologicalAddGroup B] in
theorem shift_inside {q : A → B} (h : q ∈ orbit p) (a : A) :
    shift a q ∈ orbit p := by
  obtain ⟨v,hv,rfl⟩ := lift_orbit h
  exact ((active_shift a).comp hv).mem _

theorem top_orbit (hd : Divided A) (h : Fits (d+1) p)
    (t : List A) (e : t.length = d+1) : p + walk t p ∈ orbit p := by
  induction d generalizing p t with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp e
    change p + (shift a p - p) ∈ orbit p
    rw [add_sub_cancel]
    exact shift_orbit _ _
  | succ d ih =>
    match t with
    | [] => simp at e
    | [_] => simp at e
    | a::b::l =>
      let z := walk (a::b::l) p
      have hz : z = fun _ => z 0 := top_const h _ e
      apply act_gap h hz
      by_contra hn
      obtain ⟨n,m,hm,he⟩ := oriented (fun n => shift (n • a) p) z
        (gaps_closed p).isOpen_compl hn
      obtain ⟨k,hk⟩ := hd b (m-n) (by omega)
      have e' : l.length+2 = d+1+1 := e
      have hb : walk (k::l) (inc ((m-n) • a) p) = z := by
        change walk (((m-n) • a)::k::l) p = z
        rw [balance h l e',hk]
      have hh := ih (h ((m-n) • a)) (k::l) (Nat.succ.inj e)
      rw [hb] at hh
      have ht := gap_orbit p _ (shift_inside hh (n • a))
      apply he
      have ht' : shift (n • a) (inc ((m-n) • a) p + z) =
          shift (m • a) p - shift (n • a) p + z := by
        have hmn : n • a + (m-n) • a = m • a := by rw [← add_smul,Nat.add_sub_of_le hm.le]
        funext x
        change p (x + n • a + (m-n) • a) - p (x + n • a) + z (x + n • a) =
          p (x + m • a) - p (x + n • a) + z x
        rw [add_assoc,hmn,hz]
      exact ht' ▸ ht


end Katznelson.Additive
end
