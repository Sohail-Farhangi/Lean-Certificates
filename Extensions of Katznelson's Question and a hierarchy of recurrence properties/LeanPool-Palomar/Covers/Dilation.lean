module
public import Covers.Identify

/-! Section 22. Dilation acts on integer labels and lags, never on the minimal action. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Function MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

variable {D : ℕ → Archive} {L : ℕ → ℕ} {R : Set ℕ}

def timesH (H : ℕ) (a : Record) : Record := { a with d := (H : ℤ) * a.d }

def spread (H : ℕ) (D : ℕ → Archive) (u : ℕ) : Archive :=
  ⟨(D u).question, timesH H '' (D u).records⟩

def gaps (H : ℕ) (L : ℕ → ℕ) := fun i => H * L i

theorem Directed.spread_by (d : Directed D R) {H : ℕ} (hh : 0 < H) :
    Directed (spread H D) ((H * ·) '' R) := by
  refine ⟨d.same,d.repeatQ,?_,?_⟩
  · rintro ⟨r,hr,he⟩
    exact (Nat.mul_ne_zero hh.ne' (fun h => d.pos (h ▸ hr))) he
  rintro _ ⟨a,ha,rfl⟩ hb
  obtain ⟨u,N,h⟩ := d.follow a ha hb
  refine ⟨u,N,?_⟩
  rintro _ ⟨b,hr,rfl⟩ hm he hf
  refine ⟨_,h b hr hm he hf,?_⟩
  simp only [timesH,← mul_sub,Int.natAbs_mul,Int.natAbs_natCast]

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] {T : System X}

theorem lemma22_1 (d : Directed D R) {H : ℕ} (hh : 0 < H)
    (hm : T.Minimal) (hbad : ¬ T.Recurrent ((H * ·) '' R))
    {p q : Profile} {μ : ProbabilityMeasure X}
    (hp : Good (spread H D) T (gaps H L) p μ)
    (hq : Good (spread H D) T (gaps H L) q μ) : p = q :=
  (d.spread_by hh).unique hm hbad hp hq

end Katznelson.Eleven
end
