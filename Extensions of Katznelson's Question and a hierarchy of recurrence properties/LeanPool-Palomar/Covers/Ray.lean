module
public import Covers.Turn
public import Covers.Baire
public import Covers.Tiny

/-! Density of a cyclic subgroup of the uniform closure of the finite moves. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Loom
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

variable (S : Loom)

def cut (n : ℕ) (a : Deck) : Deck := fun j => if j < n then a j else 0

theorem outside (n : ℕ) (a : Deck) : FiniteAt n (cut n a) :=
  fun _ hj => ite_eq_right (not_lt.mpr hj)

theorem cut_cont (n : ℕ) : Continuous (cut n) := by
  apply continuous_pi
  intro j
  by_cases h : j < n
  · simp only [cut,h,ite_true]; exact continuous_apply _
  simp only [cut,h,ite_false]; exact continuous_const

def ray (n : ℕ) (a : Deck) := S.turn n _ (outside n a)

theorem continuous_ray (n : ℕ) : Continuous (S.ray n) := S.turn_cont (cut_cont _) (outside n)

theorem same {n m : ℕ} {a b : Deck} (ha : FiniteAt n a) (hb : FiniteAt m b) (e : a = b) :
    S.turn n a ha = S.turn m b hb := by
  apply eq_of_home
  intro x
  change S.act n a ha x = S.act m b hb x
  apply S.coincide (n:=n+m)
  · rw [act_inp,act_inp,e]
  intro j hj
  rw [S.act_st _ (by omega : n ≤ j),S.act_st _ (by omega : m ≤ j)]

theorem ray_eq {n : ℕ} {a : Deck} (ha : FiniteAt n a) :
    S.ray n a = S.turn n a ha := by
  have e : cut n a = a := funext fun j => by
    by_cases h : j < n
    · exact ite_eq_left h
    exact (ite_eq_right h).trans (ha j (not_lt.mp h)).symm
  exact S.same (outside _ _) ha e

theorem ray_add (n : ℕ) (a b : Deck) : S.ray n (a+b) = S.ray n a * S.ray n b := by
  have e : cut n (a+b) = cut n a + cut n b := funext fun j => by
    by_cases h : j < n <;> simp [cut,h]
  have hd : FiniteAt n (cut n a + cut n b) := e ▸ outside n (a+b)
  exact (S.same (outside n (a+b)) hd e).trans (S.turn_add (outside n a) (outside n b) hd)

theorem ray_pow (n : ℕ) (a : Deck) (k : ℕ) : S.ray n (k • a) = S.ray n a ^ k := by
  induction k with
  | zero =>
    have hz : FiniteAt n 0 := fun _ _ => rfl
    rw [zero_smul,pow_zero]
    exact (S.ray_eq hz).trans (S.turn_zero hz)
  | succ k ih => rw [succ_nsmul,ray_add,ih,pow_succ]

def moves := {f | ∃ n a ha, f = S.turn n a ha}

theorem possible : CanTurn S.moves := by
  rintro _ ⟨m,a,ha,rfl⟩ _ ⟨n,b,hb,rfl⟩ U hU
  let N := m+n
  have lift (c : Deck) (hc : FiniteAt N c) {i} (h : FiniteAt i c) :
      S.ray N c = S.turn i c h := (S.ray_eq hc).trans (S.same hc h rfl)
  rw [← lift a (fun j hj => ha j (by unfold N at hj; omega)) ha] at hU
  have hu := (S.continuous_ray N).continuousAt.preimage_mem_nhds hU
  let pack (u : ℕ × ℕ → Torus) : Deck := fun i j => u (i,j)
  have hp : Continuous pack := continuous_pi fun i => continuous_pi fun j => continuous_apply _
  obtain ⟨y,hy,k,he⟩ := small_roots (uncurry a) (uncurry b)
    (U:=pack ⁻¹' (S.ray N ⁻¹' U)) ((hp.tendsto (uncurry a)) hu)
  refine ⟨_,⟨hy,N,_,outside N (pack y),rfl⟩,k,?_⟩
  rw [← ray_pow,show k • pack y = b from congrArg pack he]
  exact lift b (fun j hj => hb j (by unfold N at hj; omega)) hb

end Katznelson.Eleven.Loom
end
