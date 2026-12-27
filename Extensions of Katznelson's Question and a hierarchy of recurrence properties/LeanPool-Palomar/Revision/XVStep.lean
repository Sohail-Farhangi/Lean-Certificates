module
public import Revision.XVAbelian
public import Revision.XVCompose
public import Revision.XVChoose

/-! Taking the next layer in a finite closed central filtration. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [Right G]
    {g : R} {u : Filter ℤ}

def Reaches (g : R) (a : G) (S : Tower G) (k : ℕ) :=
  ∃ v : Filter ℤ, v.NeBot ∧ Good g v ∧ ∃ z, Limits v a z ∧ ∀ q, g ∣ q → z q ∈ S.N k

theorem advance {a : G} {S : Tower G} {k : ℕ}
    (hg : 0 < g.natDegree) (hs : IsCoprime g (Polynomial.derivative g))
    (hr : Reaches g a S k) : Reaches g a S (k+1) := by
  obtain ⟨v,hv,hg',z,hz,hi⟩ := hr
  let π := QuotientGroup.mk' (S.N (k+1))
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hker : π.ker = S.N (k+1) := QuotientGroup.ker_mk' _
  have := S.quotient (k+1)
  let H := (S.N k).map π
  have hh : IsClosed (H : Set (G ⧸ S.N (k+1))) :=
    ((S.closed k).isCompact.image hπ).isClosed
  have hc : ∀ x ∈ H, ∀ b, Commute x b := by
    rintro _ ⟨x,hx,rfl⟩ b
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (S.N (k+1)) b
    exact S.commute π k hker.ge hx y
  obtain ⟨w,hw,ht⟩ := central_returns hg' S hg hs hz π H hh hc
    (fun q hq => ⟨_,hi q hq,rfl⟩)
  have := compose_live (u:=v) g w
  obtain ⟨v',hv',he,z',hz'⟩ := refine_limits (u:=compose g v w) a
  refine ⟨v',hv',(compose_good hg' w).mono he,z',hz',fun q hq => ?_⟩
  rw [← hker,MonoidHom.mem_ker]
  exact tendsto_nhds_unique ((hπ.tendsto _).comp (hz' q))
    ((compose_limit hg' hz π hπ q (ht q hq)).mono_left he)

end Katznelson.Layers
end
