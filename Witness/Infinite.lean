module
public import Witness.InverseLimit

/-! Relate cardinal infinitude of the inverse limit to unboundedness
of the finite cyclic quotients, without assuming strict growth. -/
@[expose] public section
noncomputable section
namespace Witness.Periods
open Set Filter

variable (q : ℕ → ℕ) (hd : ∀ {i j}, i ≤ j → q i ∣ q j)

def compatible : Set ((i : ℕ) → ZMod (q i)) :=
  {x | ∀ i j (h : i ≤ j), ZMod.castHom (hd h) (ZMod (q i)) (x j) = x i}

theorem infinite_iff (hq : ∀ i, 0 < q i) :
    (compatible q hd).Infinite ↔ Tendsto q atTop atTop := by
  have hm : Monotone q := fun _ _ h => Nat.le_of_dvd (hq _) (hd h)
  have hz (i : ℕ) : NeZero (q i) := ⟨(hq i).ne'⟩
  constructor
  · intro hi
    apply hm.tendsto_atTop_atTop
    intro b
    by_contra! hb
    have hfin : (range q).Finite := (finite_lt_nat b).subset (by
      rintro _ ⟨i,rfl⟩
      exact hb i)
    have hg := (range_nonempty q).isGreatest_csSup hfin
    obtain ⟨j,hj⟩ := hg.1
    have hall (k : ℕ) : q k ≤ q j := hj.symm ▸ hg.2 (mem_range_self k)
    apply hi
    apply Set.Finite.of_injOn (f := fun x => (x j).val)
      (t := {i | i < q j}) (fun x _ => ZMod.val_lt _) _ (finite_lt_nat _)
    intro x hx y hy he
    have hxy := ZMod.val_injective _ he
    funext i
    rcases le_total i j with h|h
    · exact (hx i j h).symm.trans ((congrArg _ hxy).trans (hy i j h))
    · have hu := (hx j i h).trans (hxy.trans (hy j i h).symm)
      apply ZMod.val_injective _
      have heq := congrArg ZMod.val hu
      rw [ZMod.castHom_apply,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.cast_eq_val,
        ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt ((x i).val_lt.trans_le (hall i)),
        Nat.mod_eq_of_lt ((y i).val_lt.trans_le (hall i))] at heq
      exact heq
  · intro ht
    let f : ℕ → ((i : ℕ) → ZMod (q i)) := fun n _ => n
    have hi : Function.Injective f := by
      intro i j h
      obtain ⟨k,hk⟩ := (ht.eventually (eventually_gt_atTop (max i j))).exists
      have e := congrArg ZMod.val (congrFun h k)
      exact (ZMod.val_natCast_of_lt ((le_max_left i j).trans_lt hk)).symm.trans
        (e.trans (ZMod.val_natCast_of_lt ((le_max_right i j).trans_lt hk)))
    apply (infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩ i j h
    exact map_natCast _ n

end Witness.Periods
