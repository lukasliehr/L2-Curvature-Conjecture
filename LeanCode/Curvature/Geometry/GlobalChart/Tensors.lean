import Curvature.Geometry.ComparableCoordinates
import Curvature.Geometry.IsometricPullbacks.Volume
import Curvature.Measure.CoordinateDensity

/-!
# Coordinate arrays of tensors in a global chart

For `st:fd154-1:chart-comparison`. A diffeomorphism `z : M → ℝ³` gives a global
coordinate frame. The components of a tensor in this frame are the Cartesian components
of its pullback by `z⁻¹`, which is an isometry for the coordinate metric. This transports
the Cartesian comparisons of `MetricWeights` to `M`.
-/

open Filter MeasureTheory Set Module Manifold Matrix
open scoped ENNReal ContDiff Manifold Matrix Real Topology
noncomputable section

namespace Curvature.GlobalChart

open MetricWeights (Comparable weight matrix cartesian length)
open IsometricPullback (pull tangent)

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {g : BilinearField I M} (z : Diffeomorph I I M X ∞) {r s : ℕ}

/-- The metric `g` in the coordinates `z`. -/
def metric (g : BilinearField I M) (z : Diffeomorph I I M X ∞) : BilinearField I X :=
  inducedField I I z.symm g

/-- The standard basis as a frame of the tangent space of `ℝ³` at a point. -/
def standard (y : X) : Basis (Fin 3) ℝ (TangentSpace I y) := (b₃).toBasis

/-- The coordinate frame `∂₁, ∂₂, ∂₃` of `z` at a point of `M`. -/
def frame (x : M) : Basis (Fin 3) ℝ (TangentSpace I x) :=
  (standard (z x)).map (tangent z x).symm

/-- The array of all coordinate components of a tensor field. -/
def array (F : Tensor.Field X M r s) (x : M) :
    EuclideanSpace ℝ ((Fin r → Fin 3) × (Fin s → Fin 3)) :=
  WithLp.toLp 2 (Tensor.components (frame z x) r s (F x))

theorem frame_symm (y : X) :
    frame z (z.symm y) = (standard y).map (tangent z.symm y) := by
  have he : z ∘ z.symm = id := funext z.apply_symm_apply
  have hd := mfderiv_comp y (z.mdifferentiable (by simp) (z.symm y))
    (z.symm.mdifferentiable (by simp) y)
  rw [he, mfderiv_id] at hd
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [frame, Basis.map_apply, Basis.map_apply]
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  have h := DFunLike.congr_fun hd (standard y i)
  exact (congrArg (fun p => (standard p i : X)) (z.apply_symm_apply y)).trans h

theorem array_symm (F : Tensor.Field X M r s) (y : X) :
    array z F (z.symm y) =
      WithLp.toLp 2 (Tensor.components (b₃).toBasis r s (pull z.symm F y)) := by
  rw [array, frame_symm]
  exact congrArg _ (IsometricPullback.components z.symm F y (standard y)).symm

variable [IsManifold I ∞ M] (hg : IsRiemannian I g)

include hg

theorem riemannian : IsRiemannian I (metric g z) := CoordinateDensity.pullback_riemannian hg z.symm

/-- The density and the inverse metric in the chart. -/
theorem matrix_bounds {Q : ℝ} (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q) (y : X) :
    (Q ^ (-(3:ℝ)/2) ≤ weight (metric g z) y ∧ weight (metric g z) y ≤ Q ^ (3/2:ℝ)) ∧
    ∀ ξ : X, Q⁻¹ * ‖ξ‖^2 ≤ ξ.ofLp ⬝ᵥ (matrix (metric g z) y)⁻¹ *ᵥ ξ.ofLp ∧
      ξ.ofLp ⬝ᵥ (matrix (metric g z) y)⁻¹ *ᵥ ξ.ofLp ≤ Q * ‖ξ‖^2 := by
  simpa only [Nat.cast_ofNat] using!
    CoordinateDensity.matrix_bounds (riemannian z hg).symm hQ h y

/-- The bounds for the coefficient matrix `ρ g⁻¹` of the flux. -/
theorem flux_bounds {Q : ℝ} (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q) (y ξ : X) :
    let q := weight (metric g z) y • (matrix (metric g z) y)⁻¹
    Q ^ (-(5:ℝ)/2) * ‖ξ‖^2 ≤ ξ.ofLp ⬝ᵥ q *ᵥ ξ.ofLp ∧
      ξ.ofLp ⬝ᵥ q *ᵥ ξ.ofLp ≤ Q ^ (5/2:ℝ) * ‖ξ‖^2 := by
  have hp := zero_lt_one.trans_le hQ
  obtain ⟨⟨hl, hu⟩, hi⟩ := matrix_bounds z hg hQ h y
  have hw : 0 < weight (metric g z) y := (Real.rpow_pos_of_pos hp _).trans_le hl
  have h₁ : Q ^ (-(5:ℝ)/2) = Q ^ (-(3:ℝ)/2) * Q⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hp]; norm_num
  have h₂ : Q ^ (5/2:ℝ) = Q ^ (3/2:ℝ) * Q := by
    conv_rhs => rw [← Real.rpow_one Q, Real.rpow_one Q, ← Real.rpow_add_one hp.ne']
    norm_num
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h₁, h₂, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul hl (hi ξ).1 (by positivity) hw.le,
    mul_le_mul hu (hi ξ).2 (le_trans (by positivity) (hi ξ).1) (by positivity)⟩

theorem tensorNorm_symm (F : Tensor.Field X M r s) (y : X) :
    hg.tensorNorm (F (z.symm y)) = (riemannian z hg).tensorNorm (pull z.symm F y) :=
  (IsometricPullback.tensorNorm z.symm (riemannian z hg) hg rfl F y).symm

theorem length_pull (F : Tensor.Field X M r s) (y : X) :
    length (riemannian z hg) y (fun _ : Unit => pull z.symm F y) = hg.tensorNorm (F (z.symm y)) ∧
    cartesian (fun _ : Unit => pull z.symm F y) = ‖array z F (z.symm y)‖ := by
  rw [tensorNorm_symm z hg, array_symm, length, cartesian, Fintype.sum_unique,
    Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨Real.sqrt_sq (Real.sqrt_nonneg _), rfl⟩

/-- The pointwise comparison of the metric and Euclidean lengths, with every rank. -/
theorem pointwise {Q : ℝ} (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q)
    (F : Tensor.Field X M r s) (x : M) :
    Q ^ (-((↑(r+s) : ℝ)/2)) * ‖array z F x‖ ≤ hg.tensorNorm (F x) ∧
    hg.tensorNorm (F x) ≤ Q ^ ((↑(r+s) : ℝ)/2) * ‖array z F x‖ := by
  obtain ⟨y, rfl⟩ := z.symm.surjective x
  have hp := MetricWeights.pointwise (riemannian z hg) hQ h y (fun _ : Unit => pull z.symm F y)
  rwa [(length_pull z hg F y).1, (length_pull z hg F y).2] at hp

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The metric volume is `ρ dz`. -/
theorem volume_map : (hg.volumeMeasure b₃).map z =
    volume.withDensity fun y => ENNReal.ofReal (weight (metric g z) y) := by
  have h := MetricWeights.volume_eq (riemannian z hg)
  have he : inducedField I I z (metric g z) = g :=
    IsometricPullback.symm z.symm rfl
  rw [IsometricPullback.volume_pushforward z hg (riemannian z hg) he, h]
  rfl

theorem measurePreserving : MeasurePreserving z (hg.volumeMeasure b₃)
    (volume.withDensity fun y => ENNReal.ofReal (weight (metric g z) y)) :=
  ⟨z.continuous.measurable, volume_map z hg⟩

theorem eLpNorm_chart {G : Type*} [NormedAddCommGroup G] (f : M → G) (p : ℝ≥0∞) :
    eLpNorm (fun y => f (z.symm y)) p (MetricWeights.measure (metric g z)) =
      eLpNorm f p (hg.volumeMeasure b₃) := by
  have hm : MeasurableEmbedding z := z.toHomeomorph.measurableEmbedding
  have h := hm.eLpNorm_map_measure (g := fun y => f (z.symm y)) (p := p)
    (μ := hg.volumeMeasure b₃)
  rw [volume_map z hg] at h
  refine h.trans (congrArg (eLpNorm · p _) (funext fun x => ?_))
  exact congrArg f (z.symm_apply_apply x)

/-- The two extended tensor norms, for every exponent and every field. -/
theorem eLpNorm_bounds {Q : ℝ} (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q)
    (F : Tensor.Field X M r s) (p : ℝ≥0∞) :
    let P := Q ^ ((↑(r+s) : ℝ)/2 + 3/(2*p.toReal))
    eLpNorm (fun y => array z F (z.symm y)) p volume ≤
      ENNReal.ofReal P * eLpNorm (fun x => hg.tensorNorm (F x)) p (hg.volumeMeasure b₃) ∧
    eLpNorm (fun x => hg.tensorNorm (F x)) p (hg.volumeMeasure b₃) ≤
      ENNReal.ofReal P * eLpNorm (fun y => array z F (z.symm y)) p volume := by
  intro P
  have hP : 0 < P := Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) _
  have he := MetricWeights.extended (riemannian z hg) hQ h
    (fun y (_ : Unit) => pull z.symm F y) p
  simp only [(length_pull z hg F _).1, (length_pull z hg F _).2] at he
  rw [eLpNorm_chart z hg (fun x => hg.tensorNorm (F x)), eLpNorm_norm] at he
  refine ⟨?_, he.2⟩
  have hl := he.1
  rwa [ENNReal.ofReal_inv_of_pos hP, ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hP).ne'
    ENNReal.ofReal_ne_top] at hl

/-- The volume and `dz` have the same null sets. -/
theorem ae_iff {Q : ℝ} (hQ : 1 ≤ Q) (h : Comparable (metric g z) Q) {q : M → Prop} :
    (∀ᵐ x ∂hg.volumeMeasure b₃, q x) ↔ ∀ᵐ y : X, q (z.symm y) :=
  CoordinateDensity.ae_iff hg z.symm b₃ hQ h

end Curvature.GlobalChart
