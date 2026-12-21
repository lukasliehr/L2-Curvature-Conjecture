import Curvature.Geometry.NormalLapse.Transport
import Curvature.Geometry.VolumeEvolution.Density

/-!
# First variation at every allowed time

For `st:a30-smooth-trace:normal-lapse`, differentiate the open
representatives and then restrict to the time interval. The formulas
use fixed label vectors at all times, including both attained ends.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse
open NormalFoliation (space time)
open Atlas (differential)

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]

local notation "S" => 𝓘(ℝ,V)

variable [FiniteDimensional ℝ E]

variable {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N V} {a : M}
    {s : ℝ} {x : N}

variable [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N]
    (P : Product (V := V) I g J t X)

open Chart
open Atlas (coefficients coefficients_apply)
variable [FiniteDimensional ℝ V]

namespace Patch
variable (C : Patch I g J t X χ)

omit [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem time_mem (hw : (s,χ x) ∈ C.W) : ∀ᶠ r in 𝓝[J.carrier] s, (r,χ x) ∈ C.W :=
  mem_nhdsWithin_of_mem_nhds ((continuous_id.prodMk continuous_const).continuousAt
    |>.preimage_mem_nhds (C.block.isOpen.mem_nhds hw))

omit [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem coefficients_near (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) :
    NormalFoliation.slice C.h s =ᶠ[𝓝 (χ x)] coefficients χ (Product.G I g X s) := by
  filter_upwards [χ.open_target.mem_nhds (χ.map_source hx),
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (C.block.isOpen.mem_nhds hw)] with y hy hu
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
  exact C.spatial s hs q hq hu

omit [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem lapse_near (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) :
    NormalFoliation.slice C.n s =ᶠ[𝓝 (χ x)] Product.n I g t X s ∘ χ.symm := by
  filter_upwards [χ.open_target.mem_nhds (χ.map_source hx),
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (C.block.isOpen.mem_nhds hw)] with y hy hu
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hy
  rw [Function.comp_apply,χ.left_inv hq]
  exact C.lapse s hs q hq hu

end Patch

namespace Product

include P

theorem lapse_smooth (hs : s ∈ J.carrier) : ContMDiff S 𝓘(ℝ,ℝ) ∞ (n I g t X s) := by
  intro x
  let χ := chartAt V x
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨C,hw⟩ := P.patch hc hs hx
  have hd : ContDiffAt ℝ ∞ (fun y => C.n (s,y)) (χ x) :=
    (C.block.lapse.contDiffAt (C.block.isOpen.mem_nhds hw)).comp (χ x)
      (contDiffAt_const.prodMk contDiffAt_id)
  apply (hd.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hc hx)).congr_of_eventuallyEq
  filter_upwards [χ.open_source.mem_nhds hx,
    (χ.continuousAt hx).eventually (C.lapse_near hs hx hw)] with y hy h
  exact (h.trans (congrArg (n I g t X s) (χ.left_inv hy))).symm

theorem metric_evolution (hs : s ∈ J.carrier) (x : N) (u v : TangentSpace S x) :
    HasDerivWithinAt (fun r => G I g X r x u v)
      (-2 * n I g t X s x * P.second s x u v) J.carrier s := by
  let χ := chartAt V x
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  obtain ⟨C,hw⟩ := P.patch hc hs hx
  let L := differential hc hx
  have hd := NormalFoliation.time_derivative
    (((C.block.dh hw).clm_apply (differentiableAt_const (L u))).clm_apply
      (differentiableAt_const (L v)))
  rw [NormalFoliation.form_derivative (C.block.dh hw),C.block.metric_evolution hw,
    C.lapse s hs x hx hw,C.second P hc hs hx hw,coefficients_apply hc hx,
    show (differential hc hx).symm (L u) = u from L.symm_apply_apply _,
    show (differential hc hx).symm (L v) = v from L.symm_apply_apply _] at hd
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hs
  filter_upwards [self_mem_nhdsWithin,C.time_mem hw] with r hr hu
  dsimp only [L]
  rw [C.spatial r hr x hx hu,coefficients_apply hc hx,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem metric_interior (hs : s ∈ interior J.carrier) (x : N) (u v : TangentSpace S x) :
    HasDerivAt (fun r => G I g X r x u v) (-2 * n I g t X s x * P.second s x u v) s :=
  (P.metric_evolution (interior_subset hs) x u v).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)

theorem metric_lower {r : J} (hr : r ∈ J.lowerEnd) (x : N) (u v : TangentSpace S x) :
    HasDerivWithinAt (fun y => G I g X y x u v)
      (-2 * n I g t X r x * P.second r x u v) (Ici r.val) r.val :=
  (P.metric_evolution r.property x u v).mono_of_mem_nhdsWithin
    (by rw [← J.nhdsWithin_lower hr]; exact self_mem_nhdsWithin)

theorem metric_upper {r : J} (hr : r ∈ J.upperEnd) (x : N) (u v : TangentSpace S x) :
    HasDerivWithinAt (fun y => G I g X y x u v)
      (-2 * n I g t X r x * P.second r x u v) (Iic r.val) r.val :=
  (P.metric_evolution r.property x u v).mono_of_mem_nhdsWithin
    (by rw [← J.nhdsWithin_upper hr]; exact self_mem_nhdsWithin)

end Product
end Curvature.NormalLapse
