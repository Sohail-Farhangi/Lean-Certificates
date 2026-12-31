module

public import PCoeff.BeamTerminal

/-! # A bounded-time return to any floor of the winning tower -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}


namespace Beam
open PMix.Sectors
variable {n : ℕ} {h g c : ℝ} {hm : Measurable (Function.uncurry P)}


variable {N : ℕ} {q : X}

def arrives (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (i : Fin k) (N : ℕ) : Set X :=
  {q | ∃ a ∈ Ico 0 (x i), ∃ b ∈ Ico 0 (height p z i), ∃ c ∈ Icc 0 (N*height p z i),
    W.V.move c q = P (L p x i+a) b}

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem delayed (Z : Floor W p x z d P) 
    (hb : b ∈ Ico 0 (height p z i)) (hc : c ∈ Icc 0 (N*height p z i)) (he : W.V.move c q = P (L p x i+a) b) :
    ∃ m : ℕ, m ≤ N ∧ ∃ y ∈ Ico 0 (height p z i),
      W.V.move (m*height p z i) q = P (L p x i+a) y := by

  have h₀ : ∃ m : ℕ, m ≤ N ∧ b-c + m*height p z i ∈ Ico 0 (height p z i) := by
    rcases le_total (b-c) 0 with h|h
    · obtain ⟨m,hm,hl,hr⟩ := rounds (n:=N) (Z.high i) h (by linarith only [hb.1,hc.2])
      exact ⟨m,hm,hl,by simpa using hr⟩
    exact ⟨0,Nat.zero_le _,by simpa using
      (show b-c ∈ Ico 0 (height p z i) from ⟨h,(sub_le_self _ hc.1).trans_lt hb.2⟩)⟩
  obtain ⟨m,hm,hy⟩ := h₀
  refine ⟨m,hm,_,hy,?_⟩
  rw [show b-c + m*height p z i = b + (m*height p z i-c) by ring,← Z.up,← he,
    ← W.V.add,add_sub_cancel]

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem timely (Z : Floor W p x z d P) (hs : 0 < |s|)
    (hx : |p.jump x i| + |s| ≤ x i)
    (hn : |p.jump x i| + N*|p.jump x i| ≤ n * |s|) :
    arrives W P p x z i N ∩ miss W (p.jump x i) (height p z i) ⊆
    net W s (p.jump x i) (height p z i) n N := by
  rintro q ⟨⟨a,ha,b,hb,c,hc,he⟩,hf⟩
  obtain ⟨m,hm,y,hy,he'⟩ := delayed Z hb hc he
  exact terminal Z hs hx hn ha hy hm he' hf

end Beam
end Defect
end PMix.Fixed
