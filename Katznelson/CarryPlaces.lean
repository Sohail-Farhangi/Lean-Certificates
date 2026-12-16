module
public import Katznelson.CarryRoute

/-! Instantiate the carry test with raw digit parameters. In the two low rows lo and hi are three times the corresponding strip bases. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

def idle (q : ℤ) (f : ℤ → Tags) (h : 100 < q) (e : Quiet q f) : Place where
  q := q
  f := f
  c := 0
  key := none
  small := by simpa using h
  quiet := e
  idle _ := rfl
  charges _ _ _ _ hz := by contradiction

theorem effective {e c : ℤ} (h : |e-c| ≤ 1) : |c|-1 ≤ |e| ∧ |e| ≤ |c|+1 := by
  have := abs_sub_abs_le_abs_sub e c
  have hi := abs_sub_abs_le_abs_sub c e
  rw [abs_sub_comm c e] at hi
  omega

def high (q c : ℤ) (b : Bool) (hc : 128 ≤ |c|) (hs : 100*(|c|+1) < q) : Place where
  q := q
  f := highTag q b
  c := c
  key := some (true,b)
  small := hs
  quiet := quiet_high (by omega) b
  idle h := by contradiction
  charges := by
    rintro x rfl h z hz
    cases hz
    exact ⟨by omega, by have := effective h; omega, rfl⟩

def low (q lo hi c : ℤ) (b : Bool) (hl : 0 < lo) (hg : 10*lo ≤ hi)
    (hq : 1000*hi ≤ q) (hs : 100*(|c|+1) < q)
    (hc : if b then 20*hi+1 < |c| else 20*lo+1 < |c| ∧ |c|+1 ≤ hi) : Place where
  q := q
  f := lowTag q lo hi
  c := c
  key := some (false,b)
  small := hs
  quiet := quiet_low hl (by omega) hq
  idle h := by contradiction
  charges := by
    rintro x rfl h z hz
    cases hz
    let d : Address := ⟨x,lo,hi,hl,hg,hq⟩
    refine ⟨d,rfl,?_,rfl⟩
    have := effective h
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Address.light,Address.heavy,d]
      at hc ⊢ <;> omega

end Katznelson.Carry
end
