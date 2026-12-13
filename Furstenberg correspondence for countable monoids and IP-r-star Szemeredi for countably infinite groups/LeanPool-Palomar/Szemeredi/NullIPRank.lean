module

public import Szemeredi.NullIPWords

/-! # The twelve endpoint types imply rank thirteen, in both orders -/
@[expose] public section
noncomputable section
namespace Szemeredi.NullIP

abbrev TypePair := {p : Letter × Letter // Link p.2 p.1}

theorem twelve : Fintype.card TypePair = 12 := by decide

theorem junction {x y : F} {a b : Letter} (hx : Ends x a b) (hy : Ends y a b)
    (hj : Link b a) (hx' : q (b,a) x = 0) (hy' : q (b,a) y = 0) : x*y ∈ B := by
  intro u v huv _
  obtain ⟨rfl,rfl⟩ := huv.unique (hx.mul hy hj)
  rw [hx.q_mul hy hj,hx',hy']
  simp [edge]

theorem colorable :
    ∃ f : F → TypePair, ∀ x y, x ∉ B → y ∉ B → f x = f y → x*y ∈ B := by
  have h (x : F) : ∃ p : TypePair, x ∉ B →
      Ends x p.val.1 p.val.2 ∧ q (p.val.2,p.val.1) x = 0 := by
    by_cases hx : x ∈ B
    · exact ⟨⟨((0,true),(0,true)),link_self _⟩,fun hn => (hn hx).elim⟩
    obtain ⟨a,b,hx',hj,hq⟩ := outside hx
    exact ⟨⟨(a,b),hj⟩,fun _ => ⟨hx',hq⟩⟩
  choose f hf using h
  refine ⟨f,fun x y hx hy he => ?_⟩
  have hy' := hf y hy
  rw [← he] at hy'
  exact junction (hf x hx).1 hy'.1 (f x).property (hf x hx).2 hy'.2

theorem both_orders (l : List F) (hl : l.length = 13) :
    ∃ t : List F, t.Sublist l ∧ t ≠ [] ∧ t.length ≤ 2 ∧ t.prod ∈ B ∧ t.reverse.prod ∈ B := by
  obtain ⟨f,hf⟩ := colorable
  have h (s : List F) (hs : s.Sublist l)
      (hn : ¬ ∃ t : List F, t.Sublist l ∧ t ≠ [] ∧ t.length ≤ 2 ∧
        t.prod ∈ B ∧ t.reverse.prod ∈ B) :
      (s.map f).Nodup := by
    have he (x : F) (hx : x ∈ l) : x ∉ B := by
      intro hb
      exact hn ⟨[x],List.singleton_sublist.mpr hx,by simp,by simp,by simpa,by simpa⟩
    induction s with
    | nil => simp
    | cons x s ih =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_,ih ((List.sublist_cons_self _ _).trans hs)⟩
      intro hm
      obtain ⟨y,hy,heq⟩ := List.mem_map.mp hm
      have hx' := he x (hs.subset List.mem_cons_self)
      have hy' := he y (hs.subset (List.mem_cons_of_mem x hy))
      have hxy : [x,y].Sublist (x :: s) :=
        List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy)
      exact hn ⟨[x,y],hxy.trans hs,by simp,by simp,
        by simpa using hf x y hx' hy' heq.symm,
        by simpa using hf y x hy' hx' heq⟩
  by_contra hn
  have hc := (h l (.refl _) hn).length_le_card
  rw [List.length_map, hl, twelve] at hc
  omega

theorem rank : IPstar 13 B := by
  intro l hl
  obtain ⟨t,hs,hne,_,hp,_⟩ := both_orders l hl
  exact ⟨t.prod,⟨t,hs,hne,rfl⟩,hp⟩

theorem reverse_rank (l : List F) (hl : l.length = 13) :
    ∃ t : List F, t.Sublist l ∧ t ≠ [] ∧ t.reverse.prod ∈ B := by
  obtain ⟨t,hs,hne,_,_,hp⟩ := both_orders l hl
  exact ⟨t,hs,hne,hp⟩

end Szemeredi.NullIP
