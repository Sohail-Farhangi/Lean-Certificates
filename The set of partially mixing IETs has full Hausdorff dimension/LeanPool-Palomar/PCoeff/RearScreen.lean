module

public import PCoeff.IslandCollect
public import PCoeff.IslandNames
public import PCoeff.RearIslands
public import PCoeff.AtlasFit
public import PCoeff.AbsoluteBundleGe
public import PCoeff.LineageScreening

/-! # Arithmetic assumptions on only the prescribed history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Beds PMix.Fixed.Radial
variable {π : Equiv.Perm (Fin (n+2))} (C : Channeled π) (O : Origin C.row)
  {a p u : ℝ} {ι : Type} [Fintype ι]

namespace Rear
variable (B : Fixed.Absolute.Frame C.row) (Y : ℤ → Parcel C)
  {Q P : ℕ → ℕ} {K : ℕ} {δ σ : ℝ}
  (M : Margin C.row C.L C.R a) (F : Free (gauge C.cut M) p ι)


structure Stable (Q : ℕ → ℕ) : Prop where
  finite : (Set.range Y).Finite
  law : lawful C B Y
  uniform : Islands.Uniform (act C B ∘ Y)
  ramp : ∃ σ : ℝ, 0 < σ ∧ Islands.Ramp (act C B ∘ Y) Q σ

theorem screen (hk : 4 ≤ n+2) (hb : 4 ≤ B.dim) (ht : B.Lit C.R)
    (hd : 0 < δ) (ha : ∀ i : Gaps C.row C.L C.R, Admissible δ (B.mat i))
    (hw : Wide (B.bundle F.item) δ)
    (h : Stable C B Y Q) (T : Islands.Layout Q P K) :
    Screens C O M F (Islands.plan Y Q P) := by
  have : NeZero B.dim := ⟨by omega⟩
  obtain ⟨m,L,g,Z,hg,hz⟩ := Islands.names Y h.finite F.item
  let U : Atlas n := ⟨π,C,O,m,L⟩
  have he : B.bundle L ∘ g = B.bundle F.item := by
    change B.bundle (L ∘ g) = _
    rw [hg]
  rw [← he] at hw
  obtain ⟨ε,q,qa⟩ := Mixed.qualify F.P g
    (B.bundle_growth C.cut C.standard.1 ht hb hd ha L) hw
    (B.bundle_lattice C.cut C.standard.1 L)
    (B.bundle_ge C.cut C.standard.1 ht hb L) (U.shrunk_ge B) (U.primitive B)
  have he' : B.bundle L ∘ Z = act C B ∘ Y := by
    change act C B ∘ (L ∘ Z) = _
    rw [hz]
  obtain ⟨σ,hs,hr⟩ := h.ramp
  have hu := h.uniform
  rw [← he'] at hr hu
  obtain ⟨r,hr'⟩ := U.fit_up B hk hb
  obtain ⟨E,hE,hy⟩ := Islands.collect Z T q qa hs hr hu r
  rw [he] at qa
  obtain ⟨c,hc,hv⟩ := qa.sign_rare
  refine ⟨_,hE.union hv,fun w hw' ↦ ⟨?_,?_⟩⟩
  · obtain ⟨D,hD,hfit⟩ := hy w (by
      filter_upwards [hw'] with j hj b hu'
      exact hj b (.inl hu'))
    obtain ⟨R,d,hfit'⟩ := hr' hD hfit
    refine ⟨m,L,Islands.insertAt Z Q P (g ∘ w),d,R,?_,hfit'⟩
    change L ∘ Islands.insertAt Z Q P (g ∘ w) = Islands.insertAt Y Q P (F.item ∘ w)
    rw [Islands.mapped,hz,← Function.comp_assoc,hg]
  apply independent C B Y T h.law (f:=F.item) (ω:=w) hc
  filter_upwards [hw'] with j hj b hu'
  exact hj b (.inr hu')

end Rear

end PMix.Lineage
