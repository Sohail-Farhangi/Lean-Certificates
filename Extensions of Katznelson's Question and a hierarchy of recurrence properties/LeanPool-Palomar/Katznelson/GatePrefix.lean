module
public import Katznelson.GateBudget

/-! Propagation stops at the first full angle. No hypothesis on the later history is used. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

def Lit (g : ℕ → Gate) (n : ℕ) : Prop := ∃ i < n, (g i).1 = full

theorem prefix_bound {ε δ : ℕ → ℝ} (hn : ∀ i, 0 ≤ ε i)
    (hb : ∀ i, Budget i (ε i) (δ i))
    (g g' : ℕ → Gate) (h : ℕ → Spin) (e : ℤ) (n : ℕ)
    (hp : ∀ i < n, ¬Lit g i → Close (δ i) (g' i) (rotated i e (g i)))
    (v v' : Spin) (hv : Lit g n ∨ v' = twist (modulus n) e * v) :
    dist (walk n g' h v') (twist (modulus 0) e * walk n g h v) ≤
      ∑ i ∈ Finset.range n, ε i := by
  induction n generalizing v v' with
  | zero =>
    rcases hv with ⟨i,hi,_⟩ | rfl
    · omega
    simp [walk]
  | succ n ih =>
    specialize ih (fun i hi => hp i (by omega))
    rw [walk,walk,Finset.sum_range_succ]
    by_cases hh : Lit g n
    · exact (ih _ _ (Or.inl hh)).trans (le_add_of_nonneg_right (hn _))
    let r := rotated n e (g n)
    have eq : transform n r v' = twist (modulus n) e * transform n (g n) v := by
      rcases hv with ⟨i,hi,hi'⟩ | rfl
      · have hi0 : i = n := by
          have : ¬ i < n := fun u => hh ⟨i,u,hi'⟩
          omega
        subst i
        rw [← equivariant]
        unfold transform
        change (build _ _).F (gate (g n).1 r.2 v') =
          (build _ _).F (gate (g n).1 r.2 (twist (modulus (n+1)) e * v))
        rw [hi',gate_full r.2 v' (twist (modulus (n+1)) e * v)]
      exact equivariant _ _ _ _
    have ha := hb n g' h v' _ _ (hp n (by omega) hh)
    apply (dist_triangle _ _ _).trans
    rw [add_comm (∑ i ∈ Finset.range n, ε i)]
    apply add_le_add ha
    apply ih
    exact Or.inr (by rw [show transform n (rotated n e (g n)) v' = _ from eq,mul_assoc])

end Katznelson.Palette
end
