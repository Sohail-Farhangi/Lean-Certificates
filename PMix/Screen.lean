module

public import PMix.SignFamily
public import PMix.Band
public import PMix.Avoids

/-! # One free-law exclusion test for initial phases, interior phases and relations -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Matrix Filter Real
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k}

structure Settings (A : ι → Square k) where
  B : ℝ
  a : ℝ
  η : ℝ
  c : ℝ
  two : 2 ≤ B
  frac : 0 < a
  half : a < 1/2
  rad : 0 < η
  rate : 0 < c
  stretch : ∀ i, Stretch B (A i)

def initialBand (a : ℝ) (n : ℕ) := Set.Icc (exp (-a*n)) (1-exp (-a*n))

def Settings.reject (D : Settings A) (h : Row k) (u : List ι) (n : ℕ) (w : List ι) :=
  (u = [] ∧ failure A D.a D.η h (initialBand D.a n) n w) ∨
  failure A D.a D.η (h ᵥ* multiply A u) (band D.B (h ᵥ* multiply A u)) n w ∨
  signFailure A D.c n w

variable [Fintype ι] {P : Dictionary ι} {δ : ℝ}

theorem Qualified.screen (q : Qualified P A h δ) :
    ∃ D : Settings A, RareTest P (D.reject h) := by
  have hk := q.rich.dim
  have : NeZero k := ⟨by omega⟩
  obtain ⟨B,hB,hb⟩ := stretch_exists q.rich.adm
  obtain ⟨c,β,hc,hβ,hsg⟩ := q.sign_family
  let κ := min (δ * (1/(2*B))) (1/2)
  have hκ : 0 < κ := by
    have hd := q.rich.pos
    have hb' : 0 < B := by linarith
    unfold κ
    positivity
  obtain ⟨a,γ,η,ha,ha',hγ,hη,he⟩ := q.estimate (total h) κ hκ
  have ht : ∀ᶠ n : ℕ in atTop, ∀ (j : ℕ) (x : Row k) (S : Set ℝ),
      Direction δ x → Input (total h) κ a n x S →
        P.iid.ev j n (fun w ↦ flagOf (failure A a η x S n w)) ≤ exp (-γ*n) := by
    filter_upwards [he] with n hn
    intro j
    rw [← P.trials_free]
    apply hn
    simp [imposed]
    positivity
  have hi : RareTest P (fun _ n w ↦ failure A a η h (initialBand a n) n w) := by
    refine ⟨1,γ,zero_lt_one,hγ,?_⟩
    filter_upwards [ht] with n hn
    intro u
    rw [one_mul]
    exact hn u.length h _ q.dir (.inr ⟨q.primitive,q.ge,le_rfl,rfl⟩)
  have hb' : RareTest P (fun u n w ↦
      failure A a η (h ᵥ* multiply A u) (band B (h ᵥ* multiply A u)) n w) := by
    refine ⟨1,γ,zero_lt_one,hγ,?_⟩
    filter_upwards [ht] with n hn
    intro u
    rw [one_mul]
    have hu := q.dir.image (Admissible.words q.rich.adm u)
    exact hn _ _ _ hu (.inl ⟨fun _ hs ↦ (hu.band_upper hs).trans
      (le_trans (by norm_num) q.ge),hu.band_apart q.rich.pos B⟩)
  have hs : RareTest P (fun _ n w ↦ signFailure A c n w) := by
    refine ⟨1,β,zero_lt_one,hβ,?_⟩
    filter_upwards [hsg] with n hn
    intro u
    rw [one_mul]
    exact hn _
  refine ⟨⟨B,a,η,c,hB,ha,ha',hη,hc,hb⟩,?_⟩
  apply (hi.union (hb'.union hs)).weaken
  intro u n w hw
  exact hw.imp_left And.right

end PMix.Window
