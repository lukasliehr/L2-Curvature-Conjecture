import Curvature.Registration.Graph
import Curvature.Registration.Scalar.Smooth
import Curvature.Geometry.Temporal.Orientation.Regularity

/-!
# Pointwise data at the closure of a registered branch

In step 2 of `sc:registration:crossing-cap`, use local fields with
constant chart components to compare the tensors at different
points. The differential varies continuously in these coordinates,
including on the time faces.
-/

open Filter Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {p a : M} {Γ C : ℝ} {D : Set M}

structure ClosedData (I : ModelWithCorners ℝ E H) (g : BilinearField I M)
    (t : M → ℝ) (Y : M → Einstein.X) (L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X)
    (G : Einstein.X → Chart.Form Einstein.X) (N₀ : Einstein.X → Einstein.X)
    (U₁ Q : Set Einstein.X) (Γ C : ℝ) (p : M) : Prop where
  mem : Y p ∈ Q
  r1 : R1At I g t Y G N₀ U₁ p
  linear : L p = mvfderiv I Y p
  lapse : Curvature.lapse I g t p ≤ 1
  tilt : Registration.tilt I g t Y G N₀ p ≤ Γ
  speed : ∀ v : TangentSpace I p, Causal.Future I g (normal I g t) p v →
    ‖mvfderiv I (spatial Y) p v‖ ≤ C * mvfderiv I t p v

namespace ClosedData

variable [IsManifold I ∞ M]

/-- Local extension of a given tangent vector, in a fixed chart. -/
def field (I : ModelWithCorners ℝ E H) {p : M} (v : TangentSpace I p) (q : M) :
    TangentSpace I q := (chartD I p q).inverse (chartD I p p v)

@[simp] theorem field_self (v : TangentSpace I p) : field I v p = v :=
  (chartD_invertible I (mem_extChartAt_source p)).inverse_apply_self v

theorem differential_continuous {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : M → Z} (hf : ContMDiff I 𝓘(ℝ,Z) ∞ f) (ha : p ∈ (extChartAt I a).source) :
    ContinuousAt (fun q => (mvfderiv I f q).comp (chartD I a q).inverse) p := by
  let e := extChartAt I a
  have hc : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))
  have hd := (hc.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target a) (by simp))
    |>.comp (continuousOn_extChartAt _) e.mapsTo
  apply (hd.continuousAt (extChartAt_source_mem_nhds' ha)).congr
  filter_upwards [extChartAt_source_mem_nhds' ha] with q hq
  have ht := e.map_source hq
  have hr := extChartAt_target_subset_range a ht
  have hdf := hf.mdifferentiable (by simp) (e.symm (e q))
  have hi := mdifferentiableWithinAt_extChartAt_symm ht
  have hd' := (hdf.comp_mdifferentiableWithinAt _ hi).differentiableWithinAt
  have he := mfderiv_comp_mfderivWithin _ hdf hi (I.uniqueMDiffOn _ hr)
  rw [mfderivWithin_eq_fderivWithin,e.left_inv hq] at he
  change fderivWithin ℝ (f ∘ e.symm) e.target (e q) = _
  rw [fderivWithin_subset (extChartAt_target_subset_range a)
    (uniqueDiffOn_extChartAt_target a _ ht) hd',he]
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := (chartD_invertible I hq).surjective u
  simp only [ContinuousLinearMap.comp_apply]
  exact congrArg (mvfderiv I f q) ((DFunLike.congr_fun
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hq) v).trans
    ((chartD_invertible I hq).inverse_apply_self v).symm)

theorem field_derivative {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : M → Z} (hf : ContMDiff I 𝓘(ℝ,Z) ∞ f) (v : TangentSpace I p) :
    ContinuousAt (fun q => mvfderiv I f q (field I v q)) p :=
  (differential_continuous hf (mem_extChartAt_source p)).clm_apply continuousAt_const

omit [IsManifold I ∞ M] in
theorem field_linear (hl : Scalar.SmoothLinear I L) (v : TangentSpace I p) :
    ContinuousAt (fun q => L q (field I v q)) p := by
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨R,U,hu,hx,hr,he⟩ := hl p p hp
  have hc := (hr.continuousOn.continuousAt (hu.mem_nhds hx)).comp (continuousAt_extChartAt' hp)
  apply (hc.clm_apply (continuousAt_const (y := chartD I p p v))).congr
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (hu.mem_nhds hx)] with q hq hv
  exact DFunLike.congr_fun (he q hq hv) _

variable [FiniteDimensional ℝ E]

theorem field_pair (hg : SmoothMetric I g) (v w : TangentSpace I p) :
    ContinuousAt (fun q => g q (field I v q) (field I w q)) p := by
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨G,U,A⟩ := hg.local_extension p p hp
  have hc := A.metric.smooth.continuousOn.continuousAt (A.metric.isOpen.mem_nhds A.mem)
  have hv := (hc.comp (continuousAt_extChartAt' hp)).clm_apply
    (continuousAt_const (y := chartD I p p v))
  apply (hv.clm_apply (continuousAt_const (y := chartD I p p w))).congr
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (A.metric.isOpen.mem_nhds A.mem)]
    with q hq hu
  rw [Function.comp_apply,A.agrees ⟨(extChartAt I p).map_source hq,hu⟩,chartMetric_apply,
    (extChartAt I p).left_inv hq]
  rfl

end ClosedData
end Curvature.Registration
