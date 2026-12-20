import Curvature.Geometry.ConnectionScaling

/-!
# Scaling the entire curvature and Ricci hierarchies

These are the pointwise identities needed for `st:sequence:scaling`.
They are expressed as identities of multilinear maps on the full
ambient tangent spaces before restriction to a slice.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

theorem Chart.covJet_smul (Γ : E → Lin E (Lin E E)) (F : E → E [×q]→L[ℝ] ℝ)
    (c : ℝ) (j : ℕ) :
    covJet Γ (c • F) j = c • covJet Γ F j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [covJet_succ,covJet_succ,ih]
    funext x
    ext v
    have hd : fderiv ℝ (c • covJet Γ F j) x = c • fderiv ℝ (covJet Γ F j) x :=
      congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := covJet Γ F j) c) x
    simp only [Pi.smul_apply,smul_apply,covDeriv_apply,hd,smul_eq_mul,mul_sub,Finset.mul_sum]

end Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {g h : BilinearField I M} {c : ℝ}

theorem SameConnection.ricciJet_eq (hΓ : SameConnection I g h)
    (hg : SmoothMetric I g) (hh : SmoothMetric I h) (j : ℕ) :
    hg.ricciJet j = hh.ricciJet j := by
  letI := FiniteDimensional.complete ℝ E
  funext p
  obtain ⟨U,A⟩ := hg.representative_spec p
  obtain ⟨V,B⟩ := hh.representative_spec p
  let S := (extChartAt I p).target ∩ (U ∩ V)
  have he : EqOn (ricci (hg.representative p)) (ricci (hh.representative p)) S := by
    intro x hx
    simp only [ricci,ricciEnd,hΓ.curvature_on_overlap A B hx]
  have hs : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_extChartAt_target p).inter (A.metric.isOpen.inter B.metric.isOpen)
  have hx : extChartAt I p p ∈ S := ⟨mem_extChartAt_target p,A.mem,B.mem⟩
  have H := covJet_eqOn hs A.metric.isOpen B.metric.isOpen (fun _ hz => hz.2.1)
    (fun _ hz => hz.2.2) A.metric.smooth_christoffel B.metric.smooth_christoffel
    (hΓ.on_overlap A B) ((covTwo (E := E)).contDiff.comp_contDiffOn A.metric.smooth_ricci)
    ((covTwo (E := E)).contDiff.comp_contDiffOn B.metric.smooth_ricci)
    (fun _ hz => congrArg (covTwo (E := E)) (he hz)) j hx
  rw [SmoothMetric.ricciJet,SmoothMetric.ricciJet,ricciJetInChart,ricciJetInChart,H]

theorem SmoothMetric.jet_scale (hg : SmoothMetric I g) (hc : 0 < c) (j : ℕ) :
    (hg.scale hc).jet j = c • hg.jet j := by
  letI := FiniteDimensional.complete ℝ E
  let hh := hg.scale hc
  have hΓ := sameConnection_scale g hc
  funext p
  obtain ⟨U,A⟩ := hg.representative_spec p
  obtain ⟨V,B⟩ := hh.representative_spec p
  let S := (extChartAt I p).target ∩ (U ∩ V)
  have he : EqOn (c • curvature (hg.representative p)) (curvature (hh.representative p)) S := by
    intro x hx
    have hx' : (c • hg.representative p) x = hh.representative p x :=
      ((A.scale hc).agrees ⟨hx.1,hx.2.1⟩).trans (B.agrees ⟨hx.1,hx.2.2⟩).symm
    ext v
    rw [curvature_apply,← hx',← hΓ.curvature_on_overlap A B hx,Pi.smul_apply,smul_apply,
      curvature_apply]
    rfl
  have hs : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_extChartAt_target p).inter (A.metric.isOpen.inter B.metric.isOpen)
  have hx : extChartAt I p p ∈ S := ⟨mem_extChartAt_target p,A.mem,B.mem⟩
  have H := covJet_eqOn hs A.metric.isOpen B.metric.isOpen (fun _ hz => hz.2.1)
    (fun _ hz => hz.2.2) A.metric.smooth_christoffel B.metric.smooth_christoffel
    (hΓ.on_overlap A B) (A.metric.smooth_curvature.const_smul c)
    B.metric.smooth_curvature he j hx
  change covJet _ (c • curvature (hg.representative p)) _ _ = _ at H
  rw [covJet_smul] at H
  change hh.jet j p = _
  rw [SmoothMetric.jet,jetInChart,curvatureJet,← H]
  rfl

theorem SmoothMetric.ricciJet_scale (hg : SmoothMetric I g) (hc : 0 < c) (j : ℕ) :
    (hg.scale hc).ricciJet j = hg.ricciJet j :=
  ((sameConnection_scale g hc).ricciJet_eq hg (hg.scale hc) j).symm

end Curvature
