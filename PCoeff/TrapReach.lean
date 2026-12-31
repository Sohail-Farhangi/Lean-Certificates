module

public import PCoeff.TrapRealize
public import PCoeff.PacketAvailable
public import PCoeff.ShiningFormula

/-! # Every illuminated channel admits the prescribed coefficient -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}


/-- Reachability holds for each choice of split marker and illuminated channel.
All frequency and expansion parameters are fixed before the coefficient tends to zero. -/
theorem reach_shining (S : Shining π) : Reach S := by
  obtain ⟨Z⟩ := exists_bridge S.cut S.clean S.label
  obtain ⟨K,L,C,_,hL,hC,hw⟩ := counted_wings S
  obtain ⟨T,hT,J,N,hN⟩ := Incidence.prepare hC hL
  obtain ⟨n,hn,W,hW⟩ := hw T hT N
  obtain ⟨hε,hs⟩ := hN n hn
  obtain ⟨c,R,hc,hR,hr⟩ := Bridge.cheap W
  let P := fun j ↦ Classical.choice (hW j)
  apply W.reach hT hc (half_pos hT)
  filter_upwards [Bridge.align Z W hL hε] with u hu
  obtain ⟨m,⟨Q⟩⟩ := hu
  exact ⟨Z.center m,Bridge.realize Q P hT hR hs hr⟩

end Mosaic

end PMix.Fixed
