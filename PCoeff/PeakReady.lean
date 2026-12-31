module

public import PCoeff.PeakChannel
public import PCoeff.LevelAlternative
public import PCoeff.PeakMinimum

/-! # The split-pressure upper bound without geometric assumptions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak
open PMix.Fixed.Order Return PMix.Rauzy
open scoped Classical


structure Ready (π : Equiv.Perm (Fin k)) extends Channeled π where
  a : ℝ
  margin : Margin row L R a
  bd : Boundary cut margin (window cut standard (test row L R))
  upper : (sectionOf cut margin _ bd).Cover toMark.orders

theorem ready_exists (hk : 4 ≤ k) (h : Full π) : Nonempty (Ready π) := by
  obtain ⟨m⟩ := channel_exists hk h
  obtain ⟨_,M⟩ := m.cut.margins.exists
  obtain ⟨σ,L,B,hc⟩ := (test_cover m.cut M m.standard m.clean m.bent m.swept
    m.toMark.presents).exists
  exact ⟨⟨m,_,L,B,hc⟩⟩

def chosen (hk : 4 ≤ k) (i : Index k) := Classical.choice (ready_exists hk i.property)
def sections (hk : 4 ≤ k) (i : Index k) : Section k :=
  let m := chosen hk i
  sectionOf m.cut m.margin _ m.bd

def family (hk : 4 ≤ k) (i : Index k) := (chosen hk i).toMark.orders

theorem member (hk : 4 ≤ k) (i : Index k) : i.val ∈ family hk i := (chosen hk i).earlier
theorem covers (hk : 4 ≤ k) (i : Index k) : (sections hk i).Cover (family hk i) :=
  (chosen hk i).upper

end Peak

end PMix.Fixed
