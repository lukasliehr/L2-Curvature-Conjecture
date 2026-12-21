import Curvature.Registration.Registered
import Curvature.Geometry.MetricTransport.Connection
import Curvature.Geometry.NormalProduct.Global

/-!
# Transport of normal segments with a common clock

Step 3 of `st:P0-match:causal:local`. Equality of the clock germs
at the points of the preceding segment determines the lapse and
the pushed normal velocity. Uniqueness of the normal orbit, including
the initial point, then determines the label along the whole segment.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf Orbit)
local notation "S" => 𝓘(ℝ,X)
variable {E E' H H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I' M'}
    {t : M → ℝ} {t' : M' → ℝ} {ι : D.M → M} {ι' : D.M → M'}
    {F : ℝ × D.M → M} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I' J' g' t' ι' F')
    {e : OpenPartialHomeomorph M M'} {a b s : ℝ} {K : Set D.M}

include d d'

/-- The derivative of the isometry pushes the clock gradient to
the target gradient. This argument also applies at a face. -/
theorem match_velocity (he : Match I I' g g' t t' ι ι' a e)
    {p : M} (hp : p ∈ e.source) (ht : t' ∘ e =ᶠ[𝓝 p] t) :
    lapse I g t p = lapse I' g' t' (e p) ∧
      mfderiv I I' e p (normal I g t p) = normal I' g' t' (e p) ∧
      mfderiv I I' e p (normalVelocity I g t p) = normalVelocity I' g' t' (e p) := by
  have P : MetricTransport I I' g g' e e.source :=
    ⟨e.open_source,he.isometry.smooth,d.space.slab.dimension.trans d'.space.slab.dimension.symm,
      he.isometry.metric⟩
  have hg := P.gradient_map d.space.slab.metric.toSmoothMetric hp
    (d'.space.slab.clock.mdifferentiable one_ne_zero (e p)) d'.space.slab.metric.toSmoothMetric
  have h₀ : gradient I g (t' ∘ e) p = gradient I g t p :=
    congrArg (g p).inverse (ht.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ)))
  rw [h₀] at hg
  have hl : lapse I g t p = lapse I' g' t' (e p) := by
    rw [lapse,lapse,clockSquare,clockSquare,he.isometry.metric _ hp,hg]
  have hn : mfderiv I I' e p (normal I g t p) = normal I' g' t' (e p) := by
    rw [normal,normal,map_smul,hg,hl]
  exact ⟨hl,hn,by rw [normalVelocity,normalVelocity,map_smul,hn,hl]⟩

/-- Agreement on every point of the path follows directly from the
normal flow uniqueness theorem. The target has its own clock domain. -/
theorem match_line (hd' : d'.Smooth) (he : Match I I' g g' t t' ι ι' a e)
    {x : D.M} (hs : 0 < s) (hJ : Icc 0 s ⊆ J.carrier)
    (hseg : ∀ v ∈ Icc 0 s, F (v,x) ∈ e.source ∧ t' ∘ e =ᶠ[𝓝 (F (v,x))] t) :
    ∀ v ∈ Icc 0 s, e (F (v,x)) = F' (v,x) := by
  have hn : (Icc 0 s).Nontrivial :=
    ⟨0,left_mem_Icc.mpr hs.le,s,right_mem_Icc.mpr hs.le,hs.ne⟩
  have h := (d.product.orbit x).mono hJ ordConnected_Icc hn
  have ho : Orbit I' g' t' (Icc 0 s) (fun v => e (F (v,x))) := by
    refine ⟨(he.isometry.smooth.of_le (by simp)).comp h.path (fun v hv => (hseg v hv).1),
      fun v hv => (hseg v hv).2.eq_of_nhds.trans (h.level _ hv),fun v hv => ?_⟩
    have H := (he.isometry.differentiable (hseg v hv).1).hasMFDerivAt.comp_hasMFDerivWithinAt v
      (h.path.mdifferentiableOn one_ne_zero _ hv).hasMFDerivWithinAt
    have hh := DFunLike.congr_fun (H.mfderivWithin ((uniqueDiffOn_Icc hs).uniqueMDiffOn v hv)) (1:ℝ)
    exact hh.trans ((congrArg (mfderiv I I' e (F (v,x))) (h.velocity _ hv)).trans
      (match_velocity d d' he (hseg v hv).1 (hseg v hv).2).2.2)
  have heq : e (F (0,x)) = F' (0,x) := by
    have hh := (hseg 0 (left_mem_Icc.mpr hs.le)).1
    rw [d.initial] at hh
    rw [d.initial,d'.initial,he.labels x hh]
  have hu := d'.space.orbit_agree hd' ho (d'.product.orbit x) ordConnected_Icc J'.connected
    (left_mem_Icc.mpr hs.le) J'.zero heq
  intro v hv
  have hv' : v ∈ J'.carrier := (ho.level v hv) ▸ d'.space.slab.values _
  exact hu ⟨hv,hv'⟩

end Curvature.Registration.WaveHit
