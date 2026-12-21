import Curvature.Geometry.NormalLapse.Patch

/-!
# Transport of normal derivatives and vacuum Ricci curvature

For `st:a30-smooth-trace:normal-lapse`, metric pullback transports the
connection and its Ricci tensor on a relatively open set of allowed
parameters. In particular neither equation is imposed outside the slab.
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

include P in
omit [IsManifold 𝓘(ℝ,V) ∞ N] [IsManifold I ∞ M] in
theorem normal_map {z : ℝ × V} (hz : z ∈ (J.carrier ×ˢ χ.target) ∩ C.W) :
    fderiv ℝ C.R.f z (NormalFoliation.normal C.n z) = C.Y (C.R.f z) := by
  obtain ⟨r,y⟩ := z
  rcases hz with ⟨⟨hs,hy⟩,hw⟩
  obtain ⟨u,hu,rfl⟩ := χ.surjOn hy
  have hh := C.field r hs u hu hw
  have hm := C.metric r hs u hu hw
  rw [NormalFoliation.normal,map_smul,C.R.time_deriv P hs hu (C.sub hw),
    C.R.agrees _ hs _ hu (C.sub hw),hh.eval hm.source hh.mem,C.lapse _ hs _ hu hw,
    Product.n,normalVelocity,map_smul,inv_smul_smul₀ (lapse_pos (P.timelike _)).ne']

include P in
omit [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem normal_deriv (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W)
    (u : ℝ × V) (w : TangentSpace I (X (s,x)))
    (hw' : fderiv ℝ C.R.f (s,χ x) u = chartD I C.a (X (s,x)) w) :
    fderiv ℝ C.R.f (s,χ x) (fderiv ℝ (NormalFoliation.normal C.n) (s,χ x) u +
      christoffel C.B (s,χ x) u (NormalFoliation.normal C.n (s,χ x))) =
      chartD I C.a (X (s,x))
        (P.metric.toSmoothMetric.vectorDerivative (normal I g t) (X (s,x)) w) := by
  have hY := C.field s hs x hx hw
  have hz : (s,χ x) ∈ (J.carrier ×ˢ χ.target) ∩ C.W := ⟨⟨hs,χ.map_source hx⟩,hw⟩
  have hd := (C.block.normal_smooth.contDiffAt (C.block.isOpen.mem_nhds hw)).differentiableAt
    (by simp)
  have he := C.R.agrees _ hs _ hx (C.sub hw)
  have he' : DifferentiableAt ℝ C.Y (C.R.f (s,χ x)) := by
    rw [he]
    exact (hY.smooth.contDiffAt (hY.isOpen.mem_nhds hY.mem)).differentiableAt (by simp)
  have H := C.pull.direction_map (fun _ hz => C.normal_map P hz) hz hd he' u
  rw [hw',he] at H
  exact H.trans (P.metric.toSmoothMetric.vectorDerivative_eval P.atlas
    (P.metric.toSmoothMetric.smooth_normal P.clock P.timelike) (C.metric s hs x hx hw) hY w).symm

theorem second (hχ : χ ∈ maximalAtlas S ∞ N) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) :
    NormalFoliation.k C.n C.B (s,χ x) = coefficients χ (P.second s) (χ x) := by
  have hz : (s,χ x) ∈ (J.carrier ×ˢ χ.target) ∩ C.W := ⟨⟨hs,χ.map_source hx⟩,hw⟩
  have hm := C.metric s hs x hx hw
  have hv := C.R.space_deriv P hχ hs hx (C.sub hw)
  ext u v
  have hd := C.normal_deriv P hs hx hw _ _ (hv u)
  rw [NormalFoliation.k_apply,NormalFoliation.normalD_apply,C.pull.metric _ hz,hd,hv,
    C.R.agrees _ hs _ hx (C.sub hw),hm.eval hm.source hm.mem,coefficients_apply hχ hx,
    P.second_apply hs]

include P in
omit [IsManifold 𝓘(ℝ,V) ∞ N] in
theorem vacuum (hV : P.metric.toSmoothMetric.Vacuum) (hs : s ∈ J.carrier)
    (hx : x ∈ χ.source) (hw : (s,χ x) ∈ C.W) : ricci C.B (s,χ x) = 0 := by
  have hz : (s,χ x) ∈ (J.carrier ×ˢ χ.target) ∩ C.W := ⟨⟨hs,χ.map_source hx⟩,hw⟩
  have hm := C.metric s hs x hx hw
  have hi := chartD_invertible I hm.source
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u',hu⟩ := hi.surjective (fderiv ℝ C.R.f (s,χ x) u)
  obtain ⟨v',hv⟩ := hi.surjective (fderiv ℝ C.R.f (s,χ x) v)
  rw [C.pull.ricci_map hz,← hu,← hv,C.R.agrees _ hs _ hx (C.sub hw),
    ← P.metric.toSmoothMetric.ricciValue_on P.atlas hm hm.source hm.mem,
    SmoothMetric.ricciValue,hV]
  rfl

end Patch
end Curvature.NormalLapse
