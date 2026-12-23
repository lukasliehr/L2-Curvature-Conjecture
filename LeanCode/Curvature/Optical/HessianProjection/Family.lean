import Curvature.Angular.Sphere
import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Measure.Coarea.NullSetting
import Curvature.Measure.Coarea.Temporal
import Curvature.Strichartz.Parametrix.Joint
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A jointly smooth family of optical phases

Definition `st:A-exact:notation`, the slab over `[0,T₀]`, its measures and the family `u_ω`. A phase
of the family is an optical phase on the slab, so the one-phase fields apply to `u_ω` and `u_ω'`.
The bulk measure is `n dt dμ`. A fixed slice has its induced measure and zero bulk mass. The zero
convention for Borel complex inputs is in `Coarea.TemporalSlab.coarea_complex`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.HessianProjection

open Angular (Sphere)
open Coarea (NullSetting TemporalSlab sliceGradient)

/-- The data of the definition. The slab lies over `[0,T₀]` with a smooth clock, `𝔲` is jointly
smooth in the point and the angle, and `T(u_ω) = |∇u_ω| > 0` everywhere. -/
structure Family {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] (g : BilinearField I M) {T₀ : ℝ} (hT : 0 < T₀)
    (t : M → ℝ) (P : Time.Domain.closedInterval hT → Type*) [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] (j : ∀ r, P r → M) (𝔲 : M × Sphere → ℝ) : Prop where
  slab : TemporalSlab (V := V) I g (Time.Domain.closedInterval hT) t P j
  clock : SmoothScalar I t
  smooth : SmoothScalar (I.prod (𝓡 2)) 𝔲
  optical : ∀ (θ : Sphere) (p : M), mvfderiv I (fun q => 𝔲 (q,θ)) p (normal I g t p) =
    √(g p (sliceGradient I g t (fun q => 𝔲 (q,θ)) p) (sliceGradient I g t (fun q => 𝔲 (q,θ)) p))
  positive : ∀ (θ : Sphere) (p : M), 0 < mvfderiv I (fun q => 𝔲 (q,θ)) p (normal I g t p)

namespace Family

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M} {T₀ : ℝ}
    {hT : 0 < T₀} {t : M → ℝ} {P : Time.Domain.closedInterval hT → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M}
    {𝔲 : M × Sphere → ℝ} (F : Family (V := V) I g hT t P j 𝔲)

include F

/-- The phase `u_ω` on the slab. -/
theorem phase (θ : Sphere) : NullSetting (V := V) I g (Time.Domain.closedInterval hT) t P j
    (fun q => 𝔲 (q,θ)) where
  toTemporalSlab := F.slab
  smooth_t := F.clock
  smooth_u := F.smooth.fixed θ
  regular p h₀ := by
    have hp := F.positive θ p
    rw [F.optical,h₀,map_zero,Real.sqrt_zero] at hp
    exact lt_irrefl _ hp

/-- Each `u_ω` is an optical phase, and `b = 1/T(u_ω)`. -/
theorem phase_optical (θ : Sphere) : (F.phase θ).Optical := fun p => by
  rw [NullSetting.b,inv_inv]
  exact F.optical θ p

end Family

/-! ### The measures -/

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ V)
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A fixed slice has zero mass for `dt dμ`. -/
theorem joint_slice (r : J) : h.joint b (range (j r)) = 0 := by
  have hc : IsClosed (range (j r)) := by
    rw [h.levels]
    exact isClosed_eq h.clock.continuous continuous_const
  rw [h.joint_apply b hc.measurableSet]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have hr : ∀ᵐ s ∂volume.restrict J.carrier, s ≠ r.val := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hr,ae_restrict_mem J.connected.measurableSet] with s hs hJ
  rw [h.slice_apply b ⟨s,hJ⟩ hc.measurableSet]
  have he : j ⟨s,hJ⟩ ⁻¹' range (j r) = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨y,hy⟩ => hs ?_
    exact (h.level ⟨s,hJ⟩ x).symm.trans ((congrArg t hy.symm).trans (h.level r y))
  rw [he,measure_empty]

/-- The bulk measure is `n dt dμ`. Both bulk measures are σ-finite, a fixed slice and hence each cap
has zero bulk mass, and the induced measure of an empty slice is zero. -/
theorem bulk_measures :
    h.dV a = (h.joint b).withDensity (fun p => ENNReal.ofReal (lapse I g t p)) ∧
    SigmaFinite (h.dV a) ∧ SigmaFinite (h.joint b) ∧
    (∀ r : J, h.dV a (range (j r)) = 0 ∧ h.joint b (range (j r)) = 0) ∧
    ∀ r : J, IsEmpty (P r) → h.sliceVolume b r = 0 :=
  ⟨h.dV_eq_withDensity a b,(h.dV_properties a).2.2,(h.joint_properties b).2.2,
    fun r => ⟨(h.null_iff a b _).mpr (joint_slice h b r),joint_slice h b r⟩,
    fun r _ => h.sliceVolume_empty b r⟩

end Curvature.Optical.HessianProjection
