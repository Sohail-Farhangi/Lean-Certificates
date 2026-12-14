module

public import NilBohr.Piecewise
public import NilBohr.FurtherQuestions

/-! # The arithmetic construction of Corollary 4.5 and Remark 4.6 -/

@[expose] public section
namespace NilBohr

def offThree : Set ℕ := {n | n % 3 ≠ 0}

theorem offThree_syndetic : Syndetic offThree := by
  refine ⟨1, fun a _ => ?_⟩
  by_cases ha : a % 3 = 0
  · exact ⟨1, le_rfl, by change (a+1) % 3 ≠ 0; omega⟩
  · exact ⟨0, by decide, ha⟩

theorem offThree_not_twoLarge : ¬ TwoLarge offThree := by
  intro h
  let c : ℕ → Fin 2 := fun a => if a % 3 = 0 then 0 else 1
  obtain ⟨a, d, _, _, hd, hm⟩ := h 3 (by decide) c
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  change d % 3 ≠ 0 at hd
  simp only [c, one_mul] at h1 h2
  rw [Nat.add_mod a d] at h1
  rw [Nat.add_mod a (2*d), Nat.mul_mod 2 d] at h2
  have aux : ∀ x y : Fin 3, y.val ≠ 0 →
      (if (x.val + y.val) % 3 = 0 then (0 : Fin 2) else 1) = (if x.val = 0 then 0 else 1) →
      (if (x.val + (2%3*y.val)%3) % 3 = 0 then (0 : Fin 2) else 1) =
        (if x.val = 0 then 0 else 1) → False := by decide
  exact aux ⟨a%3, by omega⟩ ⟨d%3, by omega⟩ hd h1 h2

def liftColor (χ : ℕ → Fin 2) (n : ℕ) : Fin 3 :=
  ⟨(n + (χ n).val) % 3, Nat.mod_lt _ (by decide)⟩

theorem liftColor_mod {χ : ℕ → Fin 2} {a d : ℕ}
    (h1 : liftColor χ (a + 1*d) = liftColor χ a)
    (h2 : liftColor χ (a + 2*d) = liftColor χ a) : d % 3 = 0 := by
  have e1 := congrArg Fin.val h1
  have e2 := congrArg Fin.val h2
  simp only [liftColor, one_mul] at e1 e2
  rw [Nat.add_mod (a+d), Nat.add_mod a d, Nat.add_mod a (χ a).val] at e1
  rw [Nat.add_mod (a+2*d), Nat.add_mod a (2*d), Nat.mul_mod 2 d, Nat.add_mod a (χ a).val] at e2
  have aux : ∀ x y : Fin 3, ∀ u v w : Fin 2,
      ((x.val+y.val)%3+v.val%3)%3 = (x.val+u.val%3)%3 →
      ((x.val+(2%3*y.val)%3)%3+w.val%3)%3 = (x.val+u.val%3)%3 →
      y.val = 0 := by decide
  exact aux ⟨a%3, by omega⟩ ⟨d%3, by omega⟩ (χ a) (χ (a+d)) (χ (a+2*d)) e1 e2

theorem liftColor_decode {χ : ℕ → Fin 2} {a d j : ℕ}
    (hd : d % 3 = 0) (he : liftColor χ (a+j*d) = liftColor χ a) :
    χ (a+j*d) = χ a := by
  have hj : j*d % 3 = 0 := by rw [Nat.mul_mod, hd, mul_zero]; rfl
  have h := congrArg Fin.val he
  simp only [liftColor] at h
  exact Fin.ext (by omega)

/-- The negative half of Corollary 4.5 works for every binary obstruction. -/
theorem not_three_large_union {E : Set ℕ} (h : ¬ TwoLarge E) :
    ¬ RLarge (offThree ∪ E) 3 := by
  intro h3
  apply h
  intro k hk χ
  obtain ⟨a, d, ha, hd, hmem, hm⟩ := h3 (max 3 k) (by omega) (liftColor χ)
  have hmod := liftColor_mod (hm 1 (by omega)) (hm 2 (by omega))
  have he : d ∈ E := hmem.resolve_left (fun hn => hn hmod)
  exact ⟨a, d, ha, hd, he, fun j hj => liftColor_decode hmod (hm j (by omega))⟩

theorem NilBohrRecurrent.mono {S R : Set ℕ} (h : NilBohrRecurrent S) (hs : S ⊆ R) :
    NilBohrRecurrent R := by
  intro m hm P ε hε
  obtain ⟨d, hd, hdS, ha⟩ := h m hm P ε hε
  exact ⟨d, hd, hs hdS, ha⟩

theorem TwoLarge.mono {S R : Set ℕ} (h : TwoLarge S) (hs : S ⊆ R) : TwoLarge R := by
  intro k hk c
  obtain ⟨a,d,ha,hd,hS,hm⟩ := h k hk c
  exact ⟨a,d,ha,hd,hs hS,hm⟩

/-- Use an actual partition, removing the overlap with the first cell. -/
theorem split_offThree (E : Set ℕ) (hE : ¬ TwoLarge E) :
    Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
    ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) := by
  refine ⟨Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha), ?_, offThree_not_twoLarge,
    fun h => hE (h.mono Set.sdiff_subset)⟩
  ext n
  simp only [Set.mem_union, Set.mem_sdiff]
  tauto

end NilBohr
