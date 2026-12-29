module

public import RankOne.Rank
public import RankOne.Indicators

/-!
# The Koopman action

Pullback by the inverse shift sends the indicator of a level to the
indicator of the next level. The isometries restrict to the kernel of
integration. We identify every integer power of the restricted unitary.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

/-- Our convention is pullback under the inverse. -/
def U (k : ℤ) : Hilb S.μ →ₗᵢ[ℂ] Hilb S.μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (shift (-k)) (S.pres _)

lemma U_ae (k : ℤ) (f : Hilb S.μ) :
    S.U k f =ᵐ[S.μ] (fun x ↦ f (shift (-k) x)) :=
  Lp.coeFn_compMeasurePreserving f (S.pres _)

@[simp] lemma U_zero (f : Hilb S.μ) : S.U 0 f = f := by
  apply Lp.ext
  simpa using S.U_ae 0 f

lemma U_add (k l : ℤ) (f : Hilb S.μ) :
    S.U (k+l) f = S.U k (S.U l f) := by
  apply Lp.ext
  filter_upwards [S.U_ae (k+l) f,S.U_ae k (S.U l f),
    (S.pres (-k)).quasiMeasurePreserving.ae (S.U_ae l f)] with x h1 h2 h3
  rw [h1,h2,h3,← shift_add,neg_add_rev]

lemma U_ind (k : ℤ) {A : Set X} (hA : MeasurableSet A) :
    S.U k (ind S.μ hA) = ind S.μ (hA.preimage (shift_cont (-k)).measurable) := by
  apply Lp.ext
  filter_upwards [S.U_ae k (ind S.μ hA),
    (S.pres (-k)).quasiMeasurePreserving.ae (ind_ae S.μ hA),
    ind_ae S.μ (hA.preimage (shift_cont (-k)).measurable)] with x h1 h2 h3
  rw [h1,h2,h3]
  exact (Set.indicator_comp_right (shift (-k)) (g:=fun _ ↦ (1:ℂ))).symm

lemma U_ones (k : ℤ) : S.U k (ones S.μ) = ones S.μ := by
  rw [ones,U_ind]
  exact ind_congr _ (by simp)

lemma U_mean (k : ℤ) (g : Hilb S.μ) : ⟪ones S.μ,S.U k g⟫_ℂ = ⟪ones S.μ,g⟫_ℂ := by
  simpa only [S.U_ones] using (S.U k).inner_map_map (ones S.μ) g

lemma U_mem (k : ℤ) {g : Hilb S.μ} (hg : g ∈ meanZero S.μ) :
    S.U k g ∈ meanZero S.μ := by
  rwa [mem_zero,U_mean,← mem_zero]

def action (k : ℤ) : meanZero S.μ ≃ₗᵢ[ℂ] meanZero S.μ where
  toFun f := ⟨S.U k f,S.U_mem k f.property⟩
  invFun f := ⟨S.U (-k) f,S.U_mem _ f.property⟩
  left_inv f := by
    apply Subtype.ext
    change S.U (-k) (S.U k f) = f
    rw [← U_add,neg_add_cancel,U_zero]
  right_inv f := by
    apply Subtype.ext
    change S.U k (S.U (-k) f) = f
    rw [← U_add,add_neg_cancel,U_zero]
  map_add' x y := Subtype.ext (map_add (S.U k) _ _)
  map_smul' c x := Subtype.ext (map_smul (S.U k) c _)
  norm_map' f := (S.U k).norm_map f

lemma action_zero : S.action 0 = 1 := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Subtype.ext
  exact S.U_zero (f:Hilb S.μ)

lemma action_add (k l : ℤ) : S.action (k+l) = S.action k * S.action l := by
  apply LinearIsometryEquiv.ext
  intro f
  exact Subtype.ext (S.U_add k l _)

lemma action_pow (n : ℕ) : S.action 1 ^ n = S.action n := by
  induction n with
  | zero => simp [action_zero]
  | succ n ih => rw [pow_succ,ih,← action_add,Nat.cast_succ]

lemma action_zpow (k : ℤ) : S.action 1 ^ k = S.action k := by
  cases k with
  | ofNat n => exact (zpow_natCast _ n).trans (S.action_pow n)
  | negSucc n =>
    rw [zpow_negSucc,S.action_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← S.action_add,show (↑(n+1:ℕ):ℤ) + Int.negSucc n = 0 by omega,S.action_zero]

def ledge (s : ℕ) (i : ℤ) : Hilb S.μ := ind S.μ (R.level_meas s i)

lemma move_ledge (k : ℤ) (s : ℕ) : S.U k (S.ledge s 0) = S.ledge s k := by
  rw [ledge,U_ind]
  exact ind_congr _ (R.level_back s k)

lemma ledge_sum (s : ℕ) (J : Finset (Fin (R.h s))) :
    ind S.μ (R.selected_meas s J) = ∑ i ∈ J, S.ledge s i.val :=
  ind_sum _ (fun i : Fin (R.h s) ↦ R.level_meas s i.val) (R.floors_disjoint s) J _

lemma ledge_all (s : ℕ) :
    ind S.μ (R.tower_meas s) = ∑ i : Fin (R.h s), S.ledge s i.val :=
  ind_all _ (fun i : Fin (R.h s) ↦ R.level_meas s i.val) (R.floors_disjoint s) _

end Recipe.Realization
end RankOne
