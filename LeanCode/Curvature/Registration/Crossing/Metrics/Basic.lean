import Curvature.Registration.Crossing.Common.Basic
import Curvature.Registration.GaugeUniqueness.Jet

/-!
# Gauge coordinates and the two pullback metrics

For `sc:registration:crossing-cap`, the common inverse uses a real clock
and a spatial triple. Use the fixed linear equivalence with Euclidean
four-space to make both metrics fields for the gauge comparison.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing

open Einstein (X metric spacetime jet regular)
open Sobolev (axis)
open Temporal (Model)

local notation "A" => 𝓘(ℝ,Model)
local notation "P" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {t : M → ℝ} {Y : M → X} {G : X → Chart.Form X} {V U₁ : Set X}
    {b T : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : Harmonic.X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model} {y : X}

def O (e : OpenPartialHomeomorph M Model) : Set X := spacetime.symm ⁻¹' e.target

def Jm (e : OpenPartialHomeomorph M Model) : X → M := e.symm ∘ spacetime.symm

def Θ (Y : M → X) (e : OpenPartialHomeomorph M Model) : X → X := Y ∘ Jm e

theorem open_O (e : OpenPartialHomeomorph M Model) : IsOpen (O e) :=
  e.open_target.preimage spacetime.symm.continuous

theorem O_eq (e : OpenPartialHomeomorph M Model) : O e = spacetime '' e.target := by
  ext y
  exact ⟨fun hy => ⟨_,hy,spacetime.apply_symm_apply _⟩,by
    rintro ⟨z,hz,rfl⟩
    change spacetime.symm (spacetime z) ∈ e.target
    rwa [spacetime.symm_apply_apply]⟩

theorem Jm_mem (hy : y ∈ O e) : Jm e y ∈ e.source := e.map_target hy

private def entries (f : X → X → ℝ) : Einstein.Sym 4 :=
  Einstein.symmetric (Matrix.of fun i j => (f (axis i) (axis j) + f (axis j) (axis i)) / 2)
    (Matrix.IsSymm.ext (by intro i j; simp only [Matrix.of_apply,add_comm]))

def g₁ (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (e : OpenPartialHomeomorph M Model) : Gauge.Field :=
  fun y => entries fun u v =>
    g (Jm e y) (mfderiv P I (Jm e) y u) (mfderiv P I (Jm e) y v)

def g₂ (Y : M → X) (G : X → Chart.Form X)
    (e : OpenPartialHomeomorph M Model) : Gauge.Field :=
  fun y => entries fun u v =>
    G (Θ Y e y) (fderiv ℝ (Θ Y e) y u) (fderiv ℝ (Θ Y e) y v)

private theorem metric_entries (m : Gauge.Field) (y : X) (Q : Chart.Form X)
    (hs : ∀ u v, Q u v = Q v u) (he : m y = entries (fun u v => Q u v)) :
    metric m y = Q := by
  refine Gauge.axis_ext fun i => Gauge.axis_ext fun j => ?_
  rw [Einstein.metric_axis,he]
  change (Q (axis i) (axis j) + Q (axis j) (axis i)) / 2 = Q (axis i) (axis j)
  rw [hs (axis j)]
  ring

theorem metric₁ [FiniteDimensional ℝ E] (hg : SmoothMetric I g)
    (e : OpenPartialHomeomorph M Model) (y u v : X) :
    metric (g₁ I g e) y u v =
      g (Jm e y) (mfderiv P I (Jm e) y u) (mfderiv P I (Jm e) y v) := by
  let L : X →L[ℝ] TangentSpace I (Jm e y) := mfderiv P I (Jm e) y
  let Q : Chart.Form X := (L.precomp ℝ).comp ((g (Jm e y)).comp L)
  rw [metric_entries (g₁ I g e) y Q (fun _ _ => hg.symm _ _ _) rfl]
  rfl

theorem metric₂ (hG : Chart.IsMetricOn G V) (hy : Θ Y e y ∈ V) (u v : X) :
    metric (g₂ Y G e) y u v =
      G (Θ Y e y) (fderiv ℝ (Θ Y e) y u) (fderiv ℝ (Θ Y e) y v) := by
  let L := fderiv ℝ (Θ Y e) y
  let Q : Chart.Form X := (L.precomp ℝ).comp ((G (Θ Y e y)).comp L)
  rw [metric_entries (g₂ Y G e) y Q (fun _ _ => hG.symm _ hy _ _) rfl]
  rfl

structure MetricData (D : Set X) (m : Gauge.Field) : Prop where
  smooth : ContDiffOn ℝ ∞ m D
  units : MapsTo m D regular
  vacuum : ∀ y ∈ D, Chart.ricci (metric m) y = 0

variable (h : CommonInverse I t Y U₁ b T R ψ ψb W e)

include h

theorem Jm_smooth : ContMDiffOn P I ∞ (Jm e) (O e) :=
  h.inverse.comp spacetime.symm.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)

theorem Θ_smooth : ContDiffOn ℝ ∞ (Θ Y e) (O e) := by
  apply contMDiffOn_iff_contDiffOn.mp
  intro y hy
  exact ((h.localY _ (Jm_mem hy)).contMDiffAt.comp y
    ((Jm_smooth h).contMDiffAt ((open_O e).mem_nhds hy))).contMDiffWithinAt

theorem Jm_invertible (hy : y ∈ O e) : (mfderiv P I (Jm e) y).IsInvertible := by
  have hf : ContMDiffOn I A ∞ e e.source := by rw [h.eq]; exact h.forward
  have hL : IsLocalDiffeomorphAt A I ∞ e.symm (spacetime.symm y) :=
    ⟨{ __ := e.symm, contMDiffOn_toFun := h.inverse, contMDiffOn_invFun := hf },hy,fun _ _ => rfl⟩
  have hd := spacetime.symm.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) y
  rw [Jm,mfderiv_comp _ (hL.mdifferentiableAt (by simp)) hd,mfderiv_eq_fderiv]
  rw [spacetime.symm.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.IsInvertible.comp ⟨hL.mfderivToContinuousLinearEquiv (by simp),rfl⟩
    ⟨spacetime.symm,rfl⟩

theorem Θ_deriv (hy : y ∈ O e) (u : X) :
    fderiv ℝ (Θ Y e) y u = mvfderiv I Y (Jm e y) (mfderiv P I (Jm e) y u) := by
  have hj := ((Jm_smooth h).contMDiffAt ((open_O e).mem_nhds hy)).mdifferentiableAt (by simp)
  have he := mfderiv_comp y ((h.localY _ (Jm_mem hy)).mdifferentiableAt (by simp)) hj
  rw [mfderiv_eq_fderiv] at he
  exact DFunLike.congr_fun he u

theorem Θ_invertible (hy : y ∈ O e) : (fderiv ℝ (Θ Y e) y).IsInvertible := by
  have hi : (mfderiv I P Y (Jm e y)).IsInvertible :=
    ⟨(h.localY _ (Jm_mem hy)).mfderivToContinuousLinearEquiv (by simp),rfl⟩
  have he : fderiv ℝ (Θ Y e) y = (mfderiv I P Y (Jm e y)).comp (mfderiv P I (Jm e) y) :=
    ContinuousLinearMap.ext (Θ_deriv h hy)
  rw [he]
  exact hi.comp (Jm_invertible h hy)

end Curvature.Registration.Crossing
