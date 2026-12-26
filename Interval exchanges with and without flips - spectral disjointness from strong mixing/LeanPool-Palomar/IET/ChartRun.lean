module
public import IET.ChartMotion
public import IET.LocalSpace

/-! # Keeping finite Rauzy instructions in the limit -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
open Compress Step
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
    {L P : Layout ι} {C : Base} {r : ι → ℝ}


/-- A finite induction with dependent end layout and base. -/
structure Output (L : Layout ι) where
  P : Layout ι
  B : Base
  I : Induction L P B

namespace Output

def initial (L : Layout ι) : Output L := ⟨L, Induction.whole, Induction.identity L⟩

def grow (A : Output L) (p : Op ι) (h : p.valid A.P) : Output L :=
  ⟨_, _, A.I.followedBy (p.pair h).2⟩

/-- Instructions are stored latest first, so appending a move is cons. -/
inductive Runs (L : Layout ι) : List (Op ι) → Output L → Prop
  | nil : Runs L [] (initial L)
  | cons {w : List (Op ι)} {A : Output L} {p : Op ι}
      (prev : Runs L w A) (h : p.valid A.P) : Runs L (p::w) (A.grow p h)

theorem Runs.moves {w : List (Op ι)} {A : Output L} (h : Runs L w A) :
    Moves A.I w.length := by
  induction h with
  | nil => exact .nil L
  | cons _ h ih => exact ih.step (Op.elementary _ h)

theorem Runs.peel {w : List (Op ι)} {p : Op ι} {A : Output L} (h : Runs L (p::w) A) :
    ∃ (B : Output L) (h : p.valid B.P), Runs L w B ∧ A = B.grow p h := by
  cases h with | cons hh hp => exact ⟨_,hp,hh,rfl⟩

theorem encode {I : Induction L P C} {n : ℕ} (h : Moves I n) :
    ∃ w : List (Op ι), w.length = n ∧ Runs L w ⟨P,C,I⟩ := by
  induction h with
  | nil => exact ⟨[],rfl,.nil⟩
  | step _ he ih =>
    obtain ⟨w,hw,hh⟩ := ih
    cases he with
    | @top a b l ht hx hy =>
      let p : Op ι := (a,b,l,true)
      exact ⟨p::w,by simp [hw],hh.cons (p := p) ⟨⟨hx,hy⟩,ht⟩⟩
    | @bot a b l ht hx hy =>
      let p : Op ι := (a,b,l,false)
      exact ⟨p::w,by simp [hw],hh.cons (p := p) ⟨⟨hx,hy⟩,ht⟩⟩

def letters : List (Op ι) → ι → List ι
  | [], i => [i]
  | p::w, i => (p.letters i).flatMap (letters w)

theorem Runs.word {w : List (Op ι)} {A : Output L} (h : Runs L w A) :
    A.I.word = letters w := by
  induction h with
  | nil => rfl
  | @cons w A p _ hv ih =>
    funext i
    change (((p.pair hv).2.word i).flatMap A.I.word) = _
    rw [p.word,ih]
    rfl

variable {K : ℕ → Layout ι} {R : ℕ → ι → ℝ}

theorem run_limit (h : Minimal T L r) (ht : IntervalModel 0 1 uniform T)
    {f : Lp ℂ 2 uniform} (hl : Live ht.preserves f) (hx : Matches K R L r id)
    (w : List (Op ι)) (A : ∀ n, Output (K n)) (he : ∀ n, Runs (K n) w (A n)) :
    ∃ B : Output L, Runs L w B ∧
      Matches (fun n => (A n).P) (fun n => (A n).I.roof (R n)) B.P (B.I.roof r) id ∧
      Tendsto (fun n => (A n).B.u) atTop (𝓝 B.B.u) ∧
      Tendsto (fun n => (A n).B.a) atTop (𝓝 B.B.a) := by
  induction w generalizing A with
  | nil =>
    have heq (n : ℕ) : A n = initial (K n) := by
      have hh := he n
      generalize A n = V at hh ⊢
      cases hh
      rfl
    rw [funext heq]
    refine ⟨initial L,.nil,?_,tendsto_const_nhds,tendsto_const_nhds⟩
    have h₀ (L : Layout ι) (r : ι → ℝ) : (initial L).I.roof r = r := by
      funext i
      simp [initial,Induction.roof,Induction.identity,Induction.whole]
    simp_rw [h₀]
    exact hx
  | cons p w ih =>
    choose U hv hU heq using fun n => (he n).peel
    obtain ⟨B,hB,hm,hu,ha⟩ := ih U hU
    have hb := p.valid_limit (B.I.minimal h rfl) ht hl hm hv
    have hmb := p.move_limit hm hb hv
    obtain ⟨h₁,h₂⟩ := p.base_limit hm hb hv
    rw [funext heq]
    refine ⟨B.grow p hb,hB.cons hb,?_,hu.add (ha.mul h₁),ha.mul h₂⟩
    simp only [grow,Induction.followedBy_roof]
    exact hmb

end Output
end
end IET.Chart
