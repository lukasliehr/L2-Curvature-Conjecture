import Curvature.Registration.TerminalMargin.Columns

/-!
# Smooth ambient inverse germs of the columns

For `st:registration:comparison-margin:terminal`, separate the image
of the point from the compact image of the portion outside its local
inverse chart. On the remaining open neighbourhood the open inverse
and the inverse on the compact set coincide. This works unchanged at
the spatial rim and at both graph faces.
-/

open Filter Set Metric
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.TerminalMargin

open Harmonic (X)
open Temporal (Model)

private theorem local_inv_germ {K : Set Model} {f g : Model → Model} {x : Model}
    (hk : IsCompact K) (hc : ContinuousOn f K) (hi : InjOn f K) (hx : x ∈ K)
    {O : Set Model} (ho : IsOpen O) (hm : x ∈ O) (hg : ContDiffOn ℝ ∞ g O)
    (he : EqOn g f (K ∩ O)) (hd : Function.Injective (fderiv ℝ g x)) :
    Coarea.ExtendsAt ∞ (f '' K) (f x) (Function.invFunOn f K) := by
  obtain ⟨e,he',hx',heO,_,hinv⟩ := smoothLocalInverse_of_injective ho hm hg (by simp) hd
  have hh (z) (hz : z ∈ K) (hu : z ∈ e.source) : e z = f z := by
    rw [he']
    exact he ⟨hz,heO hu⟩
  let L := f '' (K \ e.source)
  have hl : IsClosed L :=
    ((hk.diff e.open_source).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have hL : f x ∉ L := by
    rintro ⟨z,hz,hzx⟩
    exact hz.2 ((hi hz.1 hx hzx).symm ▸ hx')
  refine ⟨e.symm,e.target \ L,e.open_target.sdiff hl,
    ⟨(hh x hx hx') ▸ e.map_source hx',hL⟩,hinv.mono sdiff_subset,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,_,hn⟩
  have hu : z ∈ e.source := by_contra fun hu => hn ⟨z,⟨hz,hu⟩,rfl⟩
  rw [hi.leftInvOn_invFunOn hz,← hh z hz hu,e.left_inv hu]

private theorem graph_invertible {g : Model → ℝ} {z : Model}
    (hg : DifferentiableAt ℝ g z) (hp : 0 < fderiv ℝ g z (1,0)) :
    Function.Injective (fderiv ℝ (graph g) z) := by
  have hd : HasFDerivAt (graph g) ((fderiv ℝ g z).prod (ContinuousLinearMap.snd ℝ ℝ X)) z :=
    hg.hasFDerivAt.prodMk hasFDerivAt_snd
  rw [hd.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,x⟩ hh
  have hx : x = 0 := congrArg Prod.snd hh
  have hs : fderiv ℝ g z (s,x) = 0 := congrArg Prod.fst hh
  subst x
  rw [show (s,(0:X)) = s • ((1,0) : Model) by simp [Prod.smul_mk],map_smul,smul_eq_mul] at hs
  rw [(mul_eq_zero.mp hs).resolve_right hp.ne']
  rfl

def inverse (p : CapParameters) (h : Model → ℝ) :=
  Function.invFunOn (graph h) p.compactDomain

namespace Columns

variable {p : CapParameters} {h : Model → ℝ} (H : Columns p h) {z : Model} {s : ℝ} {x : X}

include H

theorem inverse_left (hz : z ∈ p.compactDomain) : inverse p h (graph h z) = z :=
  (H.injective.mono p.compact_subset).leftInvOn_invFunOn hz

theorem inverse_germ (hz : z ∈ graph h '' p.compactDomain) :
    Coarea.ExtendsAt ∞ (graph h '' p.compactDomain) z (inverse p h) := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hm := p.compact_subset hx
  obtain ⟨g,D,ho,hD,hg,he⟩ := H.germ x hm
  have hdf := (hg.contDiffAt (ho.mem_nhds hD)).differentiableAt (by simp)
  have hr : g =ᶠ[𝓝[p.Eplus p.b₀] x] h :=
    he.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hD)))
  have he' : fderiv ℝ g x = fderivWithin ℝ h (p.Eplus p.b₀) x :=
    (fderivWithin_eq_fderiv (H.unique x hm) hdf).symm.trans (hr.fderivWithin_eq (he ⟨hm,hD⟩))
  have hc : ContinuousOn (graph h) p.compactDomain :=
    (H.smooth.continuousOn.mono p.compact_subset).prodMk continuous_snd.continuousOn
  exact local_inv_germ p.domain_compact hc (H.injective.mono p.compact_subset) hx
    ho hD (g := graph g) (hg.prodMk contDiffOn_snd)
    (fun _ hw => Prod.ext (he ⟨p.compact_subset hw.1,hw.2⟩) rfl)
    (graph_invertible hdf (by rw [he']; exact (H.vertical _ hm).1))

theorem strip_inverse (hz : z ∈ strip p h) :
    ∃ s ∈ Icc p.b₀ 0, inverse p h z = (s,z.2) ∧ h (s,z.2) = z.1 := by
  obtain ⟨s,hs,he⟩ := (H.range_eq hz.1).ge hz.2
  refine ⟨s,hs,?_,he⟩
  have hh : graph h (s,z.2) = z := Prod.ext he rfl
  exact (congrArg (inverse p h) hh.symm).trans
    (H.inverse_left (p.margin_subset (p.comparison_subset (p.retained hz.1 hs))))

theorem strip_inverse_germ (hz : z ∈ strip p h) :
    Coarea.ExtendsAt ∞ (strip p h) z (inverse p h) := by
  obtain ⟨g,U,ho,hm,hg,he⟩ := H.inverse_germ (H.strip_subset hz)
  exact ⟨g,U,ho,hm,hg,fun _ hy => he ⟨H.strip_subset hy.1,hy.2⟩⟩

theorem inverse_smooth : ContDiffOn ℝ ∞ (inverse p h) (graph h '' p.compactDomain) := by
  intro z hz
  obtain ⟨g,U,ho,hm,hg,he⟩ := H.inverse_germ hz
  have hu := ho.mem_nhds hm
  exact (hg.contDiffAt hu).contDiffWithinAt.congr_of_eventuallyEq_of_mem
    (he.symm.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hu))) hz

end Columns
end Curvature.Registration.TerminalMargin
