import Curvature.Calculus.IntrinsicPolynomials
import Curvature.Harmonic.Exterior.Orders.Majorant
import Curvature.Harmonic.Exterior.Orders.Integral
import Curvature.DivCurl.CurvatureByData
import Curvature.DivCurl.AmbientJets
import Curvature.DivCurl.Recovery.Commute.Basis

/-!
# Components and intrinsic lengths on a comparable chart

For `st:fd208-1:end-curvature`, the coordinate formula for Ricci
uses all terms of the arbitrary-chart expression. The derivative of
the second form includes a connection term for each of its two slots.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold Real Matrix
noncomputable section

namespace Curvature.Development.EndCurvature

open Harmonic (X metricMatrix metric_quadratic metricMatrix_two smooth_metricMatrix
  field_metricMatrix metricMatrix_ricci tensor_comparison)
open Harmonic.ExteriorChart.Orders (Box secondBase covariant connection)
open Calculus.ProductDerivative (Index Field Data step)
open Calculus.IntrinsicPolynomials (ricciEntry)
open RicciCoordinates (axis Mat)
open Initial (basis)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {χ : OpenPartialHomeomorph M X} {g k : BilinearField I M}
    {x : X}

theorem chart_data (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hk : Tensor.RegularOn basis ∞ (Tensor.ofFormField k) univ) :
    Data χ.target (metricMatrix χ g) (metricMatrix χ k) := by
  refine ⟨χ.open_target, smooth_metricMatrix hg hχ, ?_, (Harmonic.coordinate_metric hg hχ).pos⟩
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hs := (Tensor.regularOn_ofFormField_iff basis).mp hk χ hχ
  simp only [Initial.basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at hs
  exact L.contDiff.comp_contDiffOn (f := fun y i j => metricMatrix χ k y i j)
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hs i))

theorem inverse_box (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hc : Harmonic.Comparison g χ 2) (hx : x ∈ χ.target) :
    Box (metricMatrix χ g) x (√3 * 2) := by
  let G := metricMatrix χ g x
  have hp := (Harmonic.coordinate_metric hg hχ).pos _ hx
  have hi : ‖euclideanOperator G⁻¹‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    let v := euclideanOperator G⁻¹ u
    have he : G.toEuclideanLin v = u := by
      change euclideanOperator G (euclideanOperator G⁻¹ u) = _
      rw [← euclideanOperator_mul, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), euclideanOperator_one]
    have hl : (2:ℝ)⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp := by
      unfold G
      rw [metric_quadratic]
      exact (hc x hx v).1
    rw [matrix_form_inner, he] at hl
    have hh := hl.trans (real_inner_le_norm v u)
    change ‖v‖ ≤ _
    rcases (norm_nonneg v).eq_or_lt with h|h
    · rw [← h]; positivity
    exact le_of_mul_le_mul_left (by nlinarith only [hh]) h
  exact fun i j => (RicciCoordinates.entry_le G⁻¹ i j).trans
    ((MatrixBounds.frobenius_le _).trans (mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)))

theorem second_entry (hχ : χ ∈ maximalAtlas I ∞ M) (k : BilinearField I M)
    (hx : x ∈ χ.target) (a : Fin 2 → Index) :
    Tensor.inChart basis χ (Tensor.ofFormField k) Fin.elim0 a x = metricMatrix χ k x (a 0) (a 1) := by
  rw [Tensor.inChart_ofFormField basis hχ k Fin.elim0 a hx]
  simp [basis, metricMatrix, Sobolev.axis]

theorem derivative_entry (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hk : Tensor.RegularOn basis ∞ (Tensor.ofFormField k) univ) (hx : x ∈ χ.target)
    (a : Fin 3 → Index) :
    Tensor.inChart basis χ (Tensor.covariantDerivative basis hg.toSmoothMetric (Tensor.ofFormField k))
        Fin.elim0 a x = covariant secondBase 1 a (metricMatrix χ g) (metricMatrix χ k) x := by
  have hd (i : Index) (v : X) : basis.dualBasis i v = v i := by
    rw [Module.Basis.dualBasis_apply]
    exact RicciCoordinates.basis_repr v i
  have he : Tensor.inChart basis χ (Tensor.ofFormField k) Fin.elim0 (Fin.tail a) =ᶠ[𝓝 x]
      covariant secondBase 0 (Fin.tail a) (metricMatrix χ g) (metricMatrix χ k) :=
    (χ.open_target.eventually_mem hx).mono fun _ hy => second_entry hχ k hy _
  have hf : Tensor.inChart basis χ
        (Tensor.covariantDerivative basis hg.toSmoothMetric (Tensor.ofFormField k)) Fin.elim0 a x =
      Tensor.covarAt basis g χ (Tensor.ofFormField k) x (basis (a 0)) Fin.elim0 (Fin.tail a) := by
    obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
    exact Tensor.covariantDerivative_inChart hg.toSmoothMetric hχ hp isOpen_univ (mem_univ _) hk _ _
  rw [hf, Tensor.covarAt_apply, he.fderiv_eq (𝕜 := ℝ), covariant]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hd,
    show ∀ i, basis i = axis i from fun i => RicciCoordinates.basis_apply i]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
  rw [second_entry hχ k hx, connection, RicciCoordinates.Γ_chart
    (metricMatrix_two hg hχ) (smooth_metricMatrix hg hχ) hx, field_metricMatrix]
  rfl

def lengthFactor (d : ℕ) : ℝ :=
  2 ^ ((d:ℝ) / 2) * √(Fintype.card (Tensor.Index (Fin 3) 0 d) : ℝ)

theorem lengthFactor_nonneg (d : ℕ) : 0 ≤ lengthFactor d := by unfold lengthFactor; positivity

theorem length_bound (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hc : Harmonic.Comparison g χ 2) (hx : x ∈ χ.target) {d : ℕ}
    (T : Tensor.Field X M 0 d) {B : ℝ} (hb : 0 ≤ B)
    (he : ∀ a, |Tensor.inChart basis χ T Fin.elim0 a x| ≤ B) :
    hg.tensorNorm (T (χ.symm x)) ≤ lengthFactor d * B := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  rw [χ.left_inv hp, lengthFactor, mul_assoc]
  refine (tensor_comparison hg hχ (by norm_num) hc hp (T p)).2.trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]

  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  have hh := he i.2
  rw [Tensor.inChart_apply basis hχ hp] at hh
  have hi : i = (Fin.elim0, i.2) := Prod.ext (Subsingleton.elim _ _) rfl
  change ‖Tensor.components _ _ _ _ i‖ ≤ B
  rw [hi, Real.norm_eq_abs]
  exact hh

end Curvature.Development.EndCurvature
