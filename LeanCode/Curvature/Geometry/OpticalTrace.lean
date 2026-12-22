import Curvature.Geometry.OpticalTrace.Metric

/-!
# Differentiating screen traces

Lemma `st:fd010-2:screen-trace`. Apply the tensor product rule directly
to the pairing with the parallel screen metric. Subtract the pure-trace
part using the same projected connection on the open domain of the form.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField
open Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M} {F : Field E M 0 2}

local notation "I" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 1500

theorem trace_pair (hp : p ∈ U) (F : Field E M 0 2) :
    s.trace F p = s.pair F s.gamma p := by
  rw [pair,(s.isForm_gamma (finBasis ℝ E)).2 p hp]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem act_eq {u v : M → ℝ} (he : u =ᶠ[𝓝 p] v) (Z : TangentField E M) :
    Curvature.act Z u p = Curvature.act Z v p :=
  DFunLike.congr_fun (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (Z p)

theorem act_trace (hF : s.IsForm b F) (hp : p ∈ U) (Z : TangentField E M) :
    Curvature.act Z (s.trace F) p = s.trace (s.derivative b Z F) p := by
  have he : s.trace F =ᶠ[𝓝 p] s.pair F s.gamma :=
    (s.isOpen.eventually_mem hp).mono fun _ hq => s.trace_pair hq F
  have ha := act_eq he Z
  rw [ha,s.tensor_pair hF (s.isForm_gamma b) hp,s.trace_pair hp]
  have hz : s.pair F (s.derivative b Z s.gamma) p = 0 := by
    letI := tangent_finite I p
    have hy : s.projectForm (s.derivative b Z s.gamma) p = 0 := by
      change (s.fibre p).projectForm 2 (s.derivative b Z s.gamma p) = 0
      rw [s.derivative_gamma b hp Z,map_zero]
    rw [pair,hy,map_zero]
  rw [hz,add_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem act_scale {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ u U)
    (ho : IsOpen U) (hp : p ∈ U) (Z : TangentField E M) (c : ℝ) :
    Curvature.act Z (fun q => c * u q) p = c * Curvature.act Z u p := by
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hh : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) L (u p) :=
    mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt
  have hd := mfderiv_comp p hh ((hu.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,L.fderiv] at hd
  exact DFunLike.congr_fun hd (Z p)

theorem derivative_traceFree (hF : s.IsForm b F) (hp : p ∈ U) (Z : TangentField E M) :
    s.derivative b Z (s.traceFree F) p = s.traceFree (s.derivative b Z F) p := by
  letI := tangent_finite I p
  let c := ((finrank ℝ E - 2 : ℕ) : ℝ)⁻¹
  let u := fun q => c * s.trace F q
  have hu : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ u U := contMDiffOn_const.mul (s.smooth_trace hF.1)
  have he : ∀ q ∈ U, F q = (s.traceFree F + u • s.gamma) q := by
    intro q hq
    change F q = s.projectForm F q - u q • s.gamma q + u q • s.gamma q
    rw [sub_add_cancel,hF.2 q hq]
  have hG := (s.isForm_gamma b).1
  have hr : RegularOn b ∞ (u • s.gamma) U := by
    apply regular_of_values b s.isOpen
    intro W ho hw X hX
    refine ((hu.mono hw).mul (smooth_value ho (regular_mono hG hw) hX)).congr ?_
    intro q _
    simp only [value,Pi.smul_apply',map_smul,smul_eq_mul,Pi.mul_apply]
  have hh := covAlong_congr b hg s.isOpen hp he (show Z p = Z p from rfl)
  rw [covAlong_add hg Z s.isOpen hp (s.isForm_traceFree hF.1).1 hr,
    covAlong_leibniz hg Z s.isOpen hp hG hu] at hh
  have hd := congrArg ((s.fibre p).projectForm 2) hh
  rw [map_add,map_add,map_smul,map_smul] at hd
  change s.derivative b Z F p = s.derivative b Z (s.traceFree F) p +
    (Curvature.act Z u p • s.projectForm s.gamma p + u p • s.derivative b Z s.gamma p) at hd
  have hc : Curvature.act Z u p = c * s.trace (s.derivative b Z F) p :=
    (act_scale (s.smooth_trace hF.1) s.isOpen hp Z c).trans (congrArg (c * ·) (s.act_trace hF hp Z))
  rw [hc,(s.isForm_gamma b).2 p hp,s.derivative_gamma b hp,smul_zero,add_zero] at hd
  have hs : s.projectForm (s.derivative b Z F) p = s.derivative b Z F p :=
    (s.validAt hp).projectForm_projectForm _
  change _ = s.projectForm (s.derivative b Z F) p - (c * s.trace (s.derivative b Z F) p) • s.gamma p
  rw [hs]
  exact (eq_sub_iff_add_eq.mpr hd.symm)

end Curvature.Optical.ScreenField
