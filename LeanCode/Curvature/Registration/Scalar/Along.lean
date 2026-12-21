import Curvature.Registration.Scalar.Frame
import Curvature.Registration.Scalar.Connection
import Curvature.Geometry.Temporal.Along.Curve

/-!
# Covariant differentiation in the product frame

For `sc:registration:scalar-existence`, a vector along a fixed
normal line has differentiable coordinates in an ambient chart
if and only if its components in the product frame are differentiable.
The moving components contribute their ordinary derivative in
addition to the Christoffel operator along increasing real time.
All derivatives are within the given time set, including at the caps.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)
open Temporal (alongD alongCoords)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} {χ : OpenPartialHomeomorph N X} {s : ℝ} {x : N}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    (P : NormalLapse.Product (V := X) I g J t F) (hχ : χ ∈ maximalAtlas S ∞ N)
    (hx : x ∈ χ.source) {U : Set ℝ} (hU : U ⊆ J.carrier) (hs : s ∈ U)
    {a : M} {W : ∀ r : ℝ, TangentSpace I (F (r,x))} {w : ℝ → Domain} {w' : Domain}

include P hχ hx hU hs

omit hs in
private theorem chart_germ (R : NormalLapse.Rep I J F χ a) (hr : (s,χ x) ∈ R.D) :
    (fun r => (chartD I a (F (r,x))).comp (frame I g t F χ r x)) =ᶠ[𝓝[U] s]
      fun r => fderiv ℝ R.f (r,χ x) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (R.isOpen.mem_nhds hr))] with r hu hm
  exact frame_chart P hχ (hU hu) hx R hm

theorem frame_chart_smooth (ha : F (s,x) ∈ (extChartAt I a).source) :
    ContDiffWithinAt ℝ ∞ (fun r => (chartD I a (F (r,x))).comp (frame I g t F χ r x)) U s := by
  obtain ⟨R,hr⟩ := P.chart χ hχ s (hU hs) x hx a ha
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ R.f) (s,χ x) :=
    (R.smooth.fderiv_of_isOpen R.isOpen (by simp)).contDiffAt (R.isOpen.mem_nhds hr)
  have he : ContDiffAt ℝ ∞ (fun r => fderiv ℝ R.f (r,χ x)) s :=
    hd.comp s (contDiffAt_id.prodMk contDiffAt_const)
  exact he.contDiffWithinAt.congr_of_eventuallyEq_of_mem (chart_germ P hχ hx hU R hr) hs

theorem frame_chart_derivative (R : NormalLapse.Rep I J F χ a) (hr : (s,χ x) ∈ R.D)
    (hw : HasDerivWithinAt w w' U s) :
    HasDerivWithinAt (alongCoords I a (fun r => F (r,x)) (fun r => frame I g t F χ r x (w r)))
      (fderiv ℝ (fderiv ℝ R.f) (s,χ x) (1,0) (w s) + fderiv ℝ R.f (s,χ x) w') U s := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ R.f) (s,χ x) :=
    (R.smooth.fderiv_of_isOpen R.isOpen (by simp)).contDiffAt (R.isOpen.mem_nhds hr)
  have hD : HasDerivAt (fun r => fderiv ℝ R.f (r,χ x))
      (fderiv ℝ (fderiv ℝ R.f) (s,χ x) (1,0)) s :=
    (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (χ x)))
  apply (hD.hasDerivWithinAt.clm_apply hw).congr_of_eventuallyEq_of_mem _ hs
  exact (chart_germ P hχ hx hU R hr).mono fun r h => DFunLike.congr_fun h (w r)

theorem frame_differentiable (ha : F (s,x) ∈ (extChartAt I a).source)
    (hw : DifferentiableWithinAt ℝ w U s) :
    DifferentiableWithinAt ℝ
      (alongCoords I a (fun r => F (r,x)) (fun r => frame I g t F χ r x (w r))) U s :=
  ((frame_chart_smooth P hχ hx hU hs ha).differentiableWithinAt (by simp)).clm_apply hw

theorem inverse_differentiable (ha : F (s,x) ∈ (extChartAt I a).source)
    (hW : DifferentiableWithinAt ℝ (alongCoords I a (fun r => F (r,x)) W) U s) :
    DifferentiableWithinAt ℝ (fun r => (frame I g t F χ r x).inverse (W r)) U s := by
  obtain ⟨R,hr⟩ := P.chart χ hχ s (hU hs) x hx a ha
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ R.f) (s,χ x) :=
    (R.smooth.fderiv_of_isOpen R.isOpen (by simp)).contDiffAt (R.isOpen.mem_nhds hr)
  have hn := R.invertible (s,χ x) ⟨⟨hU hs,χ.map_source hx⟩,hr⟩
  letI := FiniteDimensional.complete ℝ E
  have he : ContDiffAt ℝ ∞ (fun r => (fderiv ℝ R.f (r,χ x)).inverse) s :=
    (hn.contDiffAt_map_inverse.comp _ hd).comp s (contDiffAt_id.prodMk contDiffAt_const)
  refine ((he.differentiableAt (by simp)).differentiableWithinAt.clm_apply hW)
    |>.congr_of_eventuallyEq_of_mem ?_ hs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (R.isOpen.mem_nhds hr))] with r hu hm
  have hi := R.invertible (r,χ x) ⟨⟨hU hu,χ.map_source hx⟩,hm⟩
  apply hi.injective
  rw [hi.self_apply_inverse,← frame_chart P hχ (hU hu) hx R hm,ContinuousLinearMap.comp_apply,
    (frame_invertible P hχ (hU hu) hx).self_apply_inverse]
  rfl

theorem components_alongD (hu : UniqueDiffWithinAt ℝ U s)
    (hw : HasDerivWithinAt w w' U s) (he : ∀ r ∈ U, W r = frame I g t F χ r x (w r)) :
    alongD P.metric.toSmoothMetric (fun r => F (r,x)) W U s =
      frame I g t F χ s x (w' + connection I g F J t χ (s,χ x) (w s)) := by
  obtain ⟨C,hc⟩ := P.patch hχ (hU hs) hx
  have hz : (s,χ x) ∈ (J.carrier ×ˢ χ.target) ∩ C.W :=
    ⟨⟨hU hs,χ.map_source hx⟩,hc⟩
  have hm := C.metric _ (hU hs) _ hx hc
  have hf := frame_chart P hχ (hU hs) hx C.R (C.sub hc)
  let γ := fun r => F (r,x)
  have hγ : ContinuousOn γ J.carrier :=
    continuousOn_iff_continuous_restrict.mpr
      (P.embedding.continuous.comp (continuous_id.prodMk continuous_const))
  have hd : HasDerivWithinAt (extChartAt I C.a ∘ γ) (fderiv ℝ C.R.f (s,χ x) (1,0)) U s := by
    change HasDerivWithinAt _ (fderiv ℝ C.R.f (s,χ x) (NormalFoliation.time X)) U s
    rw [C.R.time_deriv P (hU hs) hx (C.sub hc)]
    exact (P.velocity _ (hU hs) x C.a hm.source).mono hU
  have hW := (frame_chart_derivative P hχ hx hU hs C.R (C.sub hc) hw).congr_of_mem
    (f₁ := alongCoords I C.a γ W)
    (fun r hr => congrArg (chartD I C.a (F (r,x))) (he r hr)) hs
  have he' : alongCoords I C.a γ W s = fderiv ℝ C.R.f (s,χ x) (w s) := by
    change chartD I C.a (F (s,x)) (W s) = _
    rw [he s hs,← hf,ContinuousLinearMap.comp_apply]
  have hf' (v : Domain) : chartD I C.a (F (s,x)) (frame I g t F χ s x v) =
      fderiv ℝ C.R.f (s,χ x) v := DFunLike.congr_fun hf v
  apply (chartD_invertible I hm.source).injective
  rw [Temporal.alongD_chart P.metric.toSmoothMetric P.atlas hm hs hu (hγ.mono hU s hs) hd hW,
    he',hf',connection_eq C hz,map_add,
    C.pull.christoffel_map hz,C.R.agrees _ (hU hs) _ hx (C.sub hc)]
  abel

theorem frame_alongD (hu : UniqueDiffWithinAt ℝ U s) (hw : HasDerivWithinAt w w' U s) :
    alongD P.metric.toSmoothMetric (fun r => F (r,x))
      (fun r => frame I g t F χ r x (w r)) U s =
      frame I g t F χ s x (w' + connection I g F J t χ (s,χ x) (w s)) :=
  components_alongD P hχ hx hU hs hu hw (fun _ _ => rfl)

theorem inverse_alongD (hu : UniqueDiffWithinAt ℝ U s)
    (hW : HasDerivWithinAt (fun r => (frame I g t F χ r x).inverse (W r)) w' U s) :
    alongD P.metric.toSmoothMetric (fun r => F (r,x)) W U s =
      frame I g t F χ s x
        (w' + connection I g F J t χ (s,χ x) ((frame I g t F χ s x).inverse (W s))) :=
  components_alongD P hχ hx hU hs hu hW fun r hr =>
    ((frame_invertible P hχ (hU hr) hx).self_apply_inverse (W r)).symm

end Curvature.Registration.Scalar
