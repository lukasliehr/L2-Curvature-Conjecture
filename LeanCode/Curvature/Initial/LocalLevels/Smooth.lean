import Curvature.Initial.LocalLevels.Basic

/-!
# Smooth fields of the regular level foliation

The second form uses the outward normal convention with a positive
sign. Both arguments are projected before taking the pairing.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

local notation "I" => 𝓘(ℝ,V)

namespace Data

variable {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)

include D in
theorem smooth_gradient : SmoothOn (gradient I g u) U :=
  Optical.smooth_gradient D.metric.toSmoothMetric D.open_set D.smooth

include D in
theorem smooth_lapse : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (lapse g u) U := by
  have hc : ContDiffOn ℝ ∞ (fun t => (Real.sqrt t)⁻¹) (Ioi 0) :=
    isOpen_Ioi.contDiffOn_iff.mpr fun _ ht =>
      (Real.contDiffAt_sqrt (ne_of_gt ht)).inv (Real.sqrt_pos.mpr ht).ne'
  exact hc.contMDiffOn.comp
    (Optical.smooth_pair D.metric.toSmoothMetric D.open_set D.smooth_gradient D.smooth_gradient)
    (fun _ hp => D.positive hp)

include D in
theorem smooth_normal : SmoothOn (normal g u) U :=
  D.smooth_lapse.smul_section D.smooth_gradient

include D in
theorem smooth_proj {W : Set M} (ho : IsOpen W) (hw : W ⊆ U) {X : TangentField V M}
    (hX : SmoothOn X W) : SmoothOn (fun p => proj g u p (X p)) W :=
  hX.sub_section ((Optical.smooth_pair D.metric.toSmoothMetric ho (D.smooth_normal.mono hw) hX
    ).smul_section (D.smooth_normal.mono hw))

def alpha : TangentField V M :=
  D.metric.toSmoothMetric.cov (normal g u) (normal g u)

theorem smooth_alpha : SmoothOn D.alpha U :=
  D.metric.toSmoothMetric.cov_smooth D.open_set D.smooth_normal D.smooth_normal

def theta : BilinearField I M := fun p =>
  ((proj g u p).precomp ℝ).comp
    ((g p).comp ((D.metric.vectorDerivative (normal g u) p).comp (proj g u p)))

theorem theta_apply (p : M) (v w : TangentSpace I p) :
    D.theta p v w =
      g p (D.metric.vectorDerivative (normal g u) p (proj g u p v)) (proj g u p w) := rfl

theorem smooth_theta {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) :
    Tensor.RegularOn b ∞ (Tensor.ofFormField D.theta) U := by
  apply Optical.regular_of_values b D.open_set
  intro W ho hw X hX
  refine (Optical.smooth_pair D.metric.toSmoothMetric ho
    (D.metric.toSmoothMetric.cov_smooth ho (D.smooth_proj ho hw (hX 0))
      (D.smooth_normal.mono hw)) (D.smooth_proj ho hw (hX 1))).congr ?_
  intro p _
  letI := tangent_finite I p
  rw [Tensor.ofFormField, Optical.value_bilinear]
  rfl

def shape (p : M) : Module.End ℝ (TangentSpace I p) :=
  (D.metric.flat p).symm.toLinearMap.comp (D.theta p).toBilinForm

theorem shape_lower (p : M) (v w : TangentSpace I p) :
    g p (D.shape p v) w = D.theta p v w :=
  D.metric.sharp_apply ((D.theta p).toBilinForm v) w

theorem shape_tangent {p : M} (hp : p ∈ U) (v : TangentSpace I p) :
    mvfderiv I u p (D.shape p v) = 0 := by
  apply (D.normal_iff hp _).mp
  rw [D.metric.symm, D.shape_lower, D.theta_apply, D.proj_normal hp, map_zero]

def mean (p : M) : ℝ := LinearMap.trace ℝ _ (D.shape p)

end Data
end Curvature.Initial.LocalLevels
