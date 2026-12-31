module

public import PMix.ChartFlow
public import PMix.ChartScanned

/-! # Planar area and a layer of the limiting suspension -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

variable {K : Subfield ℝ} {e : K} {B : Board e (n+1)} (C : B.Rows)

variable {i : Fin (n+2)} {y : ℝ}

theorem read_domain (a : C.Points) : C.read a ∈ domain B.w B.r :=
  ⟨C.label a,Return.in_piece C a,C.ht_in a⟩

theorem read_area :
    MeasurePreserving C.read C.area (volume.restrict (domain B.w B.r)) := by
  refine ⟨C.read_meas,?_⟩
  ext S hS
  rw [Measure.map_apply C.read_meas hS,C.area_apply,Measure.restrict_apply hS]
  congr 1
  ext p
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨ha,read_domain C a⟩
  rintro ⟨hp,i,hi,hy⟩
  have he : C.read (C.put p.1 p.2) = p := Return.read_piece C hi hy
  exact ⟨_,show C.read (C.put p.1 p.2) ∈ S by rwa [he],he⟩

theorem layer_slice : C.Layer (C.read ⁻¹' sliceAt B.w i y) := by
  have he (p : C.Points) : C.read p ∈ sliceAt B.w i y ↔ C.label p = i ∧ C.ht p ∈ Ico 0 y := by
    have hv := reversal_valid (n+1)
    constructor
    · exact fun hp ↦ ⟨piece_unique B.pos (Return.in_piece C p) hp.1
        (hv.2.2 _).1 (hv.2.2 _).1,hp.2⟩
    rintro ⟨rfl,hp⟩
    exact ⟨Return.in_piece C p,hp⟩
  intro p q hl ht
  simp only [mem_preimage,he,hl,ht]

end PMix.Reversal
