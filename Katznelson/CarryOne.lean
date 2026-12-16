module
public import Katznelson.CarryPulse

/-! Projection to the four shared gauges. The low and high places need not have the same radix. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

theorem Pulse.getHigh {a : Pulse} {b : Bool} (h : a.key = (true,b)) :
    2000 ≤ a.x.q ∧ 40 < |a.x.e| ∧ ∀ z, a.g z = if z = (true,b) then a.x.delta 2 else 0 := by
  have e := a.good
  simp only [h,Valid,ite_true] at e
  refine ⟨e.1,e.2.1,fun z => ?_⟩
  rw [e.2.2,Pi.sub_apply,highTag,highTag]
  split
  · rfl
  exact sub_self _

theorem Pulse.getLow {a : Pulse} {b : Bool} (h : a.key = (false,b)) :
    ∃ d : Address, d.move = a.x ∧ (if b then d.heavy else d.light) ∧
      (∀ c, a.g (true,c) = 0) ∧ a.g (false,false) = d.move.delta d.lo ∧
        a.g (false,true) = d.move.delta d.hi := by
  have e := a.good
  simp [h,Valid] at e
  obtain ⟨d,he,hl,hg⟩ := e
  refine ⟨d,he,hl,?_,?_,?_⟩
  · intro c
    simp [hg,lowTag]
  · rw [hg,he]
    rfl
  rw [hg,he]
  rfl

def Sparse (s : Tags) := ∀ z, (ink (s z)).card ≤ 4
def Stopped (l : List Pulse) := ∀ x ∈ l, x.x.carry = 0

theorem high_case (a : Pulse) (b : Bool) (h : a.key = (true,b)) (s : Tags) (hs : Sparse s)
    (e : a.g (true,b) + s (true,b) = 0) : a.x.carry = 0 := by
  obtain ⟨hq,hc,hf⟩ := Pulse.getHigh h
  rw [hf, ite_eq_left rfl] at e
  exact solo (by decide : (0:ℤ) < 2) hq hc _ (hs _) e

theorem one_record (l t : Pulse) (b : Bool) (hl : l.key = (false,b)) (ht : t.key = (true,b))
    (s : Tags) (hs : Sparse s) (e : taps [l,t] + s = 0) : Stopped [l,t] := by
  obtain ⟨d,hd,hw,hz,h₀,h₁⟩ := Pulse.getLow hl
  have E (z : Zone) : l.g z + t.g z + s z = 0 := by
    simpa [taps] using congrFun e z
  have eq : t.x.carry = 0 := high_case t b ht s hs (by simpa [hz] using E (true,b))
  have el : l.x.carry = 0 := by
    have et := (Pulse.getHigh ht).2.2
    rw [← hd]
    cases b
    · simp only [Bool.false_eq_true,ite_false] at hw
      have := d.positive
      have := d.gap
      have := d.huge
      apply solo d.positive (by omega) hw.1 _ (hs (false,false))
      simpa [et,h₀] using E (false,false)
    simp only [ite_true] at hw
    apply solo d.pos d.huge hw _ (hs (false,true))
    simpa [et,h₁] using E (false,true)
  simp [Stopped,el,eq]


theorem two_records (l t m v : Pulse)
    (hl : l.key = (false,false)) (ht : t.key = (true,false))
    (hm : m.key = (false,true)) (hv : v.key = (true,true))
    (s : Tags) (hs : Sparse s) (e : taps [l,t,m,v] + s = 0) :
    Stopped [l,t,m,v] := by
  obtain ⟨d,hd,hw,hz,h₀,h₁⟩ := Pulse.getLow hl
  obtain ⟨f,hf,hb,hi,g₀,g₁⟩ := Pulse.getLow hm
  have E (z : Zone) : l.g z + (t.g z + (m.g z + v.g z)) + s z = 0 := by
    simpa [taps] using congrFun e z
  have et := (Pulse.getHigh ht).2.2
  have ev := (Pulse.getHigh hv).2.2
  have eq : t.x.carry = 0 := high_case t _ ht s hs (by
    simpa [hz,hi,ev] using E (true,false))
  have eu : v.x.carry = 0 := high_case v _ hv s hs (by
    simpa [hz,hi,et] using E (true,true))
  have ej := low_pair d f (by simpa using hw) (by simpa using hb)
    _ _ (hs (false,false)) (hs (false,true))
    (by simpa [et,ev,h₀,g₀] using E (false,false))
    (by simpa [et,ev,h₁,g₁] using E (false,true))
  rw [hd,hf] at ej
  simp [Stopped,eq,eu,ej]

theorem head_key {l : List Pulse} {z : Zone} {t : List Zone} (h : (l.map Pulse.key).Perm (z::t)) :
    ∃ (p : Pulse) (u : List Pulse), p.key = z ∧ l.Perm (p::u) ∧ (u.map Pulse.key).Perm t := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self ..))
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hp
  have e : (a++p::b).Perm (p::(a++b)) := List.perm_middle
  exact ⟨p,_,rfl,e,((e.map Pulse.key).symm.trans h).cons_inv⟩


theorem stopped_of_perm {l t : List Pulse} (h : l.Perm t) (e : Stopped t) : Stopped l :=
  fun x hx => e x (h.mem_iff.mp hx)

theorem stopped {l : List Pulse} (hk : Keys (l.map Pulse.key))
    (s : Tags) (hs : Sparse s) (e : taps l + s = 0) : Stopped l := by
  rcases hk with ⟨b,h⟩|h
  · obtain ⟨a,t,ha,p,h⟩ := head_key h
    obtain ⟨u,r,hu,q,h⟩ := head_key h
    have hr : r = [] := by simpa using h.length_eq
    subst r
    have eq := p.trans (q.cons a)
    rw [taps_perm eq] at e
    exact stopped_of_perm eq (one_record _ _ _ ha hu _ hs e)
  obtain ⟨a,t,ha,p,h⟩ := head_key h
  obtain ⟨b,t,hb,q,h⟩ := head_key h
  obtain ⟨c,t,hc,f,h⟩ := head_key h
  obtain ⟨d,r,hd,g,h⟩ := head_key h
  have hr : r = [] := by simpa using h.length_eq
  subst r
  have eq := p.trans ((q.trans ((f.trans (g.cons c)).cons b)).cons a)
  rw [taps_perm eq] at e
  exact stopped_of_perm eq (two_records _ _ _ _ ha hb hc hd _ hs e)

theorem Keys.length {l : List Zone} (h : Keys l) : l.length ≤ 4 := by
  rcases h with ⟨b,h⟩|h <;> rw [h.length_eq] <;> simp

end Katznelson.Carry
end
