module

public import Szemeredi.CapBasic

/-! # Faithfulness by reduction modulo five

Multiply the two rotation matrices and their inverses by five. Their
reductions have four distinct image lines. A line is killed only by the
matrix belonging to the inverse letter. This argument uses the original
three-dimensional matrices directly.
-/
@[expose] public section
noncomputable section
namespace Szemeredi.Cap

abbrev Letter := Fin 2 × Bool
abbrev Triple (R : Type*) := R × R × R

def seed (R : Type*) [CommRing R] : Triple R := (0,0,1)

def step {R : Type*} [CommRing R] (a : Letter) (p : Triple R) : Triple R :=
  let s : R := if a.2 then 1 else -1
  if a.1 = 0 then
    (4*s*p.2.2 + 3*p.1, 5*p.2.1, 3*p.2.2 - 4*s*p.1)
  else
    (5*p.1, 3*p.2.1 - 4*s*p.2.2, 4*s*p.2.1 + 3*p.2.2)

def walk (R : Type*) [CommRing R] : List Letter → Triple R
  | [] => seed R
  | a :: l => step a (walk R l)

theorem step_smul {R : Type*} [CommRing R] (a : Letter) (r : R) (p : Triple R) :
    step a (r • p) = r • step a p := by
  by_cases h : a.1 = 0 <;> cases hs : a.2 <;> simp [step,h,hs,Prod.ext_iff] <;>
    refine ⟨?_,?_,?_⟩ <;> ring

def castTriple {R : Type*} [CommRing R] (p : Triple ℤ) : Triple R :=
  ((p.1 : R),(p.2.1 : R),(p.2.2 : R))

theorem walk_cast (R : Type*) [CommRing R] (l : List Letter) :
    castTriple (R := R) (walk ℤ l) = walk R l := by
  induction l with
  | nil => simp [walk,castTriple,seed]
  | cons a l ih =>
    rw [walk,walk,← ih]
    by_cases h : a.1 = 0 <;> cases hs : a.2 <;> simp [step,h,hs,castTriple]

def direction (a : Letter) : Triple (ZMod 5) := step a (seed (ZMod 5))

theorem direction_nonzero : ∀ a : Letter, (direction a).2.2 ≠ 0 := by decide

theorem transfer : ∀ a b : Letter, (a.1 = b.1 → a.2 = b.2) →
    ∃ r : ZMod 5, r ≠ 0 ∧ step a (direction b) = r • direction a := by decide

theorem nonzero_product : ∀ r s : ZMod 5, r ≠ 0 → s ≠ 0 → r*s ≠ 0 := by decide

theorem surviving (a : Letter) (l : List Letter) (h : FreeGroup.IsReduced (a :: l)) :
    ∃ r : ZMod 5, r ≠ 0 ∧ walk (ZMod 5) (a :: l) = r • direction a := by
  induction l generalizing a with
  | nil => exact ⟨1,by decide,by rw [one_smul]; rfl⟩
  | cons b l ih =>
    obtain ⟨hj,hr⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨r,hr',he⟩ := ih b hr
    obtain ⟨s,hs,hs'⟩ := transfer a b hj
    exact ⟨r*s,nonzero_product _ _ hr' hs,by rw [walk,he,step_smul,hs',mul_smul]⟩

theorem step_real (a : Letter) (p : Vec) :
    step a p = (5 : ℝ) • rho (FreeGroup.mk [a]) p := by
  rcases a with ⟨i,_|_⟩
  · simp only [rho,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton,
      Bool.cond_false,← rot_neg]
    change step (i,false) p = (5 : ℝ) • spin i (-gamma) p
    by_cases h : i = 0 <;> simp [step,spin,h,cos_gamma,sin_gamma,Prod.ext_iff] <;>
      constructor <;> ring
  · simp only [rho,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton,
      Bool.cond_true]
    change step (i,true) p = (5 : ℝ) • spin i gamma p
    by_cases h : i = 0 <;> simp [step,spin,h,cos_gamma,sin_gamma,Prod.ext_iff] <;>
      constructor <;> ring

theorem walk_real (l : List Letter) :
    walk ℝ l = (5 : ℝ)^l.length • rho (FreeGroup.mk l) (seed ℝ) := by
  induction l with
  | nil =>
    change seed ℝ = (5 : ℝ)^0 • rho 1 (seed ℝ)
    rw [pow_zero,one_smul,map_one,lin_one]
  | cons a l ih =>
    have he : FreeGroup.mk (a :: l) = FreeGroup.mk [a] * FreeGroup.mk l := by rw [FreeGroup.mul_mk]; rfl
    rw [walk,ih,step_smul,step_real,smul_smul,List.length_cons,pow_succ,he,map_mul,lin_mul]

/-- A nonempty reduced word moves the y-axis basis vector. -/
theorem moves_seed (g : F) (hg : g ≠ 1) : rho g (seed ℝ) ≠ seed ℝ := by
  intro h
  have he := walk_real g.toWord
  rw [FreeGroup.mk_toWord,h,← walk_cast] at he
  have hy : (walk ℤ g.toWord).2.2 = (5 : ℤ)^g.toWord.length := by
    have h' := congrArg (fun p : Vec => p.2.2) he
    simp only [castTriple,seed,Prod.smul_snd,smul_eq_mul,mul_one] at h'
    exact_mod_cast h'
  have hw : (walk (ZMod 5) g.toWord).2.2 = 0 := by
    rw [← walk_cast,castTriple]
    simp only [hy,Int.cast_pow]
    rw [show ((5 : ℤ) : ZMod 5) = 0 by decide,zero_pow]
    exact (List.length_pos_of_ne_nil (mt FreeGroup.toWord_eq_nil_iff.mp hg)).ne'
  have hr := FreeGroup.isReduced_toWord (x := g)
  cases hl : g.toWord with
  | nil => exact hg (FreeGroup.toWord_eq_nil_iff.mp hl)
  | cons a l =>
    rw [hl] at hr hw
    obtain ⟨s,hs,he'⟩ := surviving a l hr
    rw [he'] at hw
    exact nonzero_product _ _ hs (direction_nonzero a) hw

theorem faithful : Function.Injective rho := by
  intro a b h
  by_contra hn
  apply moves_seed (a⁻¹*b) (mt inv_mul_eq_one.mp hn)
  rw [map_mul,map_inv,h,inv_mul_cancel,lin_one]

end Szemeredi.Cap
