module
public import IET.ChartPaths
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

open IET.Boundary Mixing
variable {σ : Measure Frequency} {m c : ℝ}


variable {N : ℕ}


def Layout.base (L : Layout ι) (i : ι) : Base :=
  ⟨L.x i,L.w i,L.pos i,(L.domain i).1,(L.domain i).2⟩

variable {X Y : State T ι σ m c} {e : Label ι N}

theorem Link.exists_arrow (h : Link X e Y) :
    ∃ I : Induction X.L Y.L (X.L.base e.letter), Moves I e.steps.length ∧
      I.word = Output.letters e.steps ∧ I.roof X.r = Y.r := by
  obtain ⟨_,_,⟨P,B,I⟩,hh,hu,ha,hP,hr⟩ := h
  change P = Y.L at hP
  have hB : B = X.L.base e.letter := by
    cases B
    dsimp at hu ha
    simp [Layout.base,hu,ha]
  subst B
  subst P
  exact ⟨I,hh.moves,hh.word,hr⟩

def Link.arrow (h : Link X e Y) : Induction X.L Y.L (X.L.base e.letter) :=
  h.exists_arrow.choose

theorem Link.moves (h : Link X e Y) : Moves h.arrow e.steps.length :=
  h.exists_arrow.choose_spec.1

theorem Link.word (h : Link X e Y) : h.arrow.word = Output.letters e.steps :=
  h.exists_arrow.choose_spec.2.1

theorem Link.roof (h : Link X e Y) : h.arrow.roof X.r = Y.r :=
  h.exists_arrow.choose_spec.2.2

theorem Link.balanced (h : Link X e Y) : h.arrow.Balanced := h.moves.balanced

theorem Link.phase (h : Link X e Y) :
    (Y.ν : Measure _) = (X.ν : Measure _).map (Clock.pull e.D.toAddMonoidHom) := by
  rw [h.2.1]
  rfl

theorem Link.coord (h : Link X e Y) :
    ∀ i, e.D (Clock.letter i) = Prefix.gain Clock.letter (h.arrow.word i) := by
  have he := h.2.2
  obtain ⟨A,hh,_⟩ := he
  rw [h.word,← hh.word]
  exact e.D_spec hh

end
end IET.Chart
