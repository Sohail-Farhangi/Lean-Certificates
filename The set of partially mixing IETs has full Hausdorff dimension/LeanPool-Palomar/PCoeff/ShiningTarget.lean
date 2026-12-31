module

public import PCoeff.RearScreen
public import PCoeff.IslandModel
public import PCoeff.IslandLevel
public import PCoeff.IslandSupply
public import PCoeff.AbsoluteChannel
public import PCoeff.LineageCentral
public import PCoeff.PlantFades
public import PCoeff.SplitFades

/-! # Supplying the lower pressure argument from one stable target history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Radial
open scoped Classical
variable {π : Equiv.Perm (Fin (n+2))} (S : Shining π) {u p : ℝ}


def Witness (u : ℝ) :=
  ∃ (Y : ℤ → Parcel S.toChanneled) (Q : ℕ → ℕ), (∀ i, i < Q i) ∧
    Rear.Stable S.toChanneled S.base Y Q ∧ Central S.toChanneled u Y ∧
    ∀ i, i ≠ 0 → Y i ∈ Plant.safe (window S.cut S.standard (test S.row S.L S.R) u)

def Reach := ∀ᶠ u in 𝓝[>] (0:ℝ), Witness S u

set_option maxHeartbeats 800000 in
theorem from_open_chart {g : Bool} (hk : 4 ≤ n+2) (nonflat : ¬Fixed.Order.Flat S.row)
    (O : Origin S.row) (hg : O.CleanOrder g) (h : Reach S) :
    (sectionOf S.cut S.margin _ S.bd).Insert Set.univ g := by
  obtain ⟨F,δ,hd,_,ha,hw⟩ :=
    S.base.wide S.cut S.label.axis S.unflat S.clean S.lit S.four
  apply insert_from_models S.cut S.margin S.standard S.clean _ O S.bd hg
    (show (0:ℝ) < ((n+2:ℕ):ℝ) by positivity)
  have hf := safe_alphabet S.cut S.standard _ (fades S.cut S.standard S.bent S.swept)
    F.finite_toSet
  filter_upwards [h,hf,target_of_hit S.toChanneled S.margin,self_mem_nhdsWithin,
    (eventually_lt_nhds (Defect.Room.fine_pos (n+2) S.small)).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))] with u hu hF hT hu' hs p _ _
  obtain ⟨Y,Q,hQ,hy,ht,hz⟩ := hu
  have ht' := hT (Y 1) Y ht (hz 1 one_ne_zero) hz
  refine ⟨1,one_pos,Eventually.of_forall fun m ↦
    ⟨Absolute.Frame.table F (m*1),?_,?_⟩⟩
  · exact fun w h' ↦ hF _ w (Absolute.Frame.table_mem w h')
  intro ι _ D ho hsafe hp ε he
  apply island_model S.cut S.margin S.standard S.clean D Y hy.finite hQ hp he
  intro P K V
  exact level_test S.toChanneled O S.margin D (Y 1) Y V nonflat hu' hs hsafe ht'
    (Rear.screen S.toChanneled O S.base Y S.margin D hk S.four S.lit hd ha
      (hw S.margin D ho) hy V)

theorem from_target {g : Bool} (hk : 4 ≤ n+2) (full : Peak.Full π)
    (O : Origin S.row) (hg : O.CleanOrder g) (h : Reach S) :
    (sectionOf S.cut S.margin _ S.bd).Insert Set.univ g :=
  from_open_chart S hk (Channeled.Spot.nonflat S.toChanneled full) O hg h

end PMix.Lineage
