module

public import PCoeff.PacketRepresent

/-! # Ordinary wings with a finite prefix census -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
open Mosaic.Bridge
variable {p : ℕ} {π : Equiv.Perm (Fin (p+2))} (S : Shining π) {K L T ρ : ℝ} {n : ℕ}

variable {ι η : Type} [Fintype ι] [Fintype η]
    (D : Pack (gauge S.cut S.margin) K ρ n ι η) {δ : ℝ}

theorem assemble_counted (hK : 0 < K) (ht : 0 < T) (hw : Wide (S.base.bundle D.item) δ)
    (hf : Boost.Fast (S.base.bundle D.item) δ (8*T) D.law) :
    ∃ W : Wings S K (loss S.cut S.standard S.clean S.margin K ρ) T n,
      ∀ j, Nonempty (Representatives W (Pack.entropy (gauge S.cut S.margin) K) j) := by
  let : TopologicalSpace (ι ⊕ η) := ⊥
  let : DiscreteTopology (ι ⊕ η) := ⟨rfl⟩
  let : MeasurableSpace (ι ⊕ η) := borel _
  let : BorelSpace (ι ⊕ η) := ⟨rfl⟩
  obtain ⟨V,N,hV⟩ := LocalTest.rays (P := D.F.law) (Q := D.H.law) D.pos D.lt hw ht
    (S.base.bundle_lattice S.cut S.standard.1 D.item)
    (S.base.bundle_ge S.cut S.standard.1 S.lit S.four D.item) hf
  refine ⟨⟨ι ⊕ η,D.item,D.H.pos,?_,δ,hw,V,N,
    fun b ↦ {ω | LocalTest.Clear (Pass V ρ T) b N ω},?_,?_⟩,?_⟩
  · intro i
    apply (D.roof i).trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply Nat.cast_le.mpr
    cases i
    · exact D.H.pos
    · exact le_rfl
  · intro b ω hω m hm j
    have hh := hω m hm j
    exact ⟨hh.1,hh.2.1⟩
  · intro b
    obtain ⟨μ,hm,hb,hf⟩ := hV b
    exact rich S.cut S.standard S.clean S.margin D V hK
      (loss_le S.cut S.standard S.clean S.margin D.pos D.H.pos b) hb hf
  exact counted _ D hK (fun i ↦ ⟨i,rfl⟩)

end Thread

end PMix.Fixed
