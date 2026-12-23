import Curvature.Initial.EnergyComparison.Metric
import Curvature.Parabolic.GraphSetting.Metric
import Curvature.Strichartz.FixedFace.Classical

/-!
# The norms of the cap in matrix form and on the slices

For `st:wave:cap-trace` and its callers. The energies `E, E_g` and the extended second derivatives
`D, D_g` of the cap use a metric given by its matrix, while the slices of a product use its
bilinear forms. Both describe the same inverse metric in every slot, the same volume and the
same Christoffel symbols. Weak derivatives are unique. Hence for a class with smooth
representatives the norms are those of the classical differential and of the classical covariant
Hessian, and an extended norm bounds them without any comparison of the metric with the flat one.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Topology ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strichartz.CapTrace

open Angular (Space)
open Chart (christoffel)
open FixedFace (smooth_differential)
open Initial.EnergyComparison (Covectors D Dg E Eg connection first metricFirst metricSecond
  second)
open Initial.MetricCoefficients (oneNorm twoNorm scalarNorm)
open Parabolic.Graph (Field)
open Restart.Completed (Energy Positive Square arr arrE arr₂ axes inv leafVolume length length₂)
open Restart.Completed.Background (hessian)
open RicciCoordinates (Mat field form)
open Sobolev (Gradient HasWeakGradient axis hasWeakDeriv_of_contDiffOn)

section Matrix

theorem gram_axes (A : Mat 3) : Chart.gram (form A) (axes 3) = A := RicciCoordinates.gram_form A

theorem inv_form (A : Mat 3) (i j : Fin 3) : inv (form A) i j = A⁻¹ i j := by
  rw [inv,gram_axes]

theorem positive_form {A : Mat 3} (hA : A.PosDef) : Positive (form A) :=
  ⟨RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian),
    fun _ hv => Parabolic.Graph.form_positive hA hv⟩

theorem density_form {A : Mat 3} (hA : A.PosDef) : Restart.Completed.density (form A) = √A.det := by
  have h : Restart.Completed.density (form A) = √|(Chart.gram (form A) (axes 3)).det| := rfl
  rw [h,gram_axes,abs_of_pos hA.det_pos]

theorem pair_form (A : Mat 3) (U W : Space →L[ℝ] ℂ) :
    (Initial.MetricCoefficients.pair A⁻¹ (arr U) (arr W)).re =
      Restart.Completed.pair (form A) U W := by
  rw [← Restart.Completed.re_herm]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [inv_form]
  rfl

theorem pair₂_form (A : Mat 3) (T : Space →L[ℝ] Space →L[ℝ] ℂ) :
    (Initial.MetricCoefficients.pair₂ A⁻¹ (arr₂ T)).re =
      Restart.Completed.pair₂ (form A) T T := by
  simp only [Initial.MetricCoefficients.pair₂,Restart.Completed.pair₂,Complex.re_sum,
    Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inv_form,← pair_form]
  rfl

end Matrix

section Fields

variable {g : Field} (hg : Initial.Inversion.Metric g)
include hg

theorem volume_form : leafVolume (field g) = Initial.Continuity.dV g :=
  congrArg (Measure.withDensity volume) (funext fun x =>
    congrArg ENNReal.ofReal (density_form (hg.positive x)))

theorem one_form (U : Space → Space →L[ℝ] ℂ) : oneNorm g (fun x => arr (U x)) =
    eLpNorm (fun x => length (field g x) (U x)) 2 (leafVolume (field g)) := by
  rw [volume_form hg]
  exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => congrArg Real.sqrt (pair_form (g x) _ _))

theorem two_form (T : Space → Space →L[ℝ] Space →L[ℝ] ℂ) : twoNorm g (fun x => arr₂ (T x)) =
    eLpNorm (fun x => length₂ (field g x) (T x)) 2 (leafVolume (field g)) := by
  rw [volume_form hg]
  exact congrArg (fun F => eLpNorm F 2 _) (funext fun x => congrArg Real.sqrt (pair₂_form (g x) _))

theorem metric_two : RicciCoordinates.Metric₂ g univ :=
  ⟨isOpen_univ,(contDiff_infty.mp hg.smooth 2).contDiffOn,
    fun x _ => Matrix.isHermitian_iff_isSymm.mp (hg.positive x).isHermitian,
    fun x _ => (hg.positive x).det_pos.ne'⟩

/-- The Christoffel symbols of the matrix are those of the form. -/
theorem connection_form (U : Space →L[ℝ] ℂ) (x : Space) (i j : Fin 3) :
    Initial.MetricCoefficients.Gamma_mul g x (arr U) i j =
      U (christoffel (field g) x (axis i) (axis j)) := by
  rw [Initial.MetricCoefficients.Gamma_mul_apply,Restart.Completed.apply_eq_sum U]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RicciCoordinates.Γ_chart (metric_two hg) hg.smooth.contDiffOn (mem_univ x) k i j,
    Complex.real_smul]
  rfl

end Fields

section Norms

variable {g : Field}

theorem dV_ac (g : Field) : Initial.Continuity.dV g ≪ volume := withDensity_absolutelyContinuous _ _

theorem oneNorm_congr {F F' : Space → Gradient 3 ℂ} (h : F =ᵐ[volume] F') :
    oneNorm g F = oneNorm g F' :=
  eLpNorm_congr_ae ((dV_ac g).ae_le (h.mono fun x hx => by simp only [hx]))

theorem twoNorm_congr {F F' : Space → Gradient 3 (Gradient 3 ℂ)} (h : F =ᵐ[volume] F') :
    twoNorm g F = twoNorm g F' :=
  eLpNorm_congr_ae ((dV_ac g).ae_le (h.mono fun x hx => by simp only [hx]))

theorem weak_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : Space → V} {G G' : Space → Gradient 3 V} (h : HasWeakGradient ⊤ f G)
    (h' : HasWeakGradient ⊤ f G') : G =ᵐ[volume] G' := by
  have e := h.unique h'
  rwa [Opens.coe_top,Measure.restrict_univ] at e

/-- The extended norm of the weak gradient bounds the norm of every weak gradient. -/
theorem first_le {f : Square ℂ} {G : Space → Gradient 3 ℂ} (h : HasWeakGradient ⊤ f G) :
    eLpNorm G 2 volume ≤ first f :=
  le_iInf₂ fun Y hY => ((eLpNorm_congr_ae (weak_ae h hY)).trans (Lp.enorm_def Y).symm).le

theorem second_le {F : Covectors} {G : Space → Gradient 3 (Gradient 3 ℂ)}
    (h : HasWeakGradient ⊤ F G) : eLpNorm G 2 volume ≤ second F :=
  le_iInf₂ fun Y hY => ((eLpNorm_congr_ae (weak_ae h hY)).trans (Lp.enorm_def Y).symm).le

theorem metricFirst_le {f : Square ℂ} {G : Space → Gradient 3 ℂ} (h : HasWeakGradient ⊤ f G) :
    oneNorm g G ≤ metricFirst g f :=
  le_iInf₂ fun _ hY => (oneNorm_congr (weak_ae h hY)).le

/-- The extended norm of the covariant derivative bounds the norm of `Y - Γ F` for every weak
gradient Y of F. -/
theorem metricSecond_le {F : Covectors} {G : Space → Gradient 3 (Gradient 3 ℂ)}
    (h : HasWeakGradient ⊤ F G) : twoNorm g (G - connection g F) ≤ metricSecond g F := by
  refine le_iInf₂ fun H hH => (twoNorm_congr ?_).le
  filter_upwards [weak_ae h hH] with x hx
  rw [Pi.sub_apply,hx,Pi.add_apply,add_sub_cancel_right]

end Norms

section Smooth

variable {v w : Space → ℂ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)

include hw in
theorem weak_scalar {f : Space → ℂ} (hf : f =ᵐ[volume] w) :
    HasWeakGradient ⊤ f fun x => arr (fderiv ℝ w x) :=
  ⟨(hw.continuous.locallyIntegrable.congr hf.symm).locallyIntegrableOn _,fun j =>
    (hasWeakDeriv_of_contDiffOn (hw.of_le (by simp)).contDiffOn (axis j)).congr
      (ae_restrict_of_ae hf.symm) .rfl⟩

include hv in
theorem weak_covector {F : Space → Gradient 3 ℂ}
    (hF : F =ᵐ[volume] fun x => arr (fderiv ℝ v x)) :
    HasWeakGradient ⊤ F fun x => arr₂ (fderiv ℝ (fderiv ℝ v) x) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (m := ∞) (by simp)
  have ha : ContDiff ℝ ∞ fun x => arr (fderiv ℝ v x) := (arrE 3 ℂ).contDiff.comp hd
  refine ⟨(ha.continuous.locallyIntegrable.congr hF.symm).locallyIntegrableOn _,fun j => ?_⟩
  refine (hasWeakDeriv_of_contDiffOn (ha.of_le (by simp)).contDiffOn (axis j)).congr
    (ae_restrict_of_ae hF.symm) (ae_restrict_of_ae (Eventually.of_forall fun x => ?_))
  exact DFunLike.congr_fun ((arrE 3 ℂ).toContinuousLinearMap.hasFDerivAt.comp x
    (hd.differentiable (by simp) x).hasFDerivAt).fderiv (axis j)

variable {z : Energy} (h₁ : (z.fst.value : Space → ℂ) =ᵐ[volume] v)
    (h₂ : (z.snd : Space → ℂ) =ᵐ[volume] w)

include hv h₁ in
theorem gradient_ae : (z.fst.gradient : Space → Gradient 3 ℂ) =ᵐ[volume]
    fun x => arr (fderiv ℝ v x) := by
  filter_upwards [smooth_differential hv h₁] with x hx
  rw [← hx]
  exact (Restart.Completed.arr_cov _).symm

include hv h₁ h₂ in
/-- `E(v,w) = ‖D_xv‖₂ + ‖w‖₂`. -/
theorem energy_eq : E z =
    eLpNorm (fun x => arr (fderiv ℝ v x)) 2 volume + eLpNorm w 2 volume := by
  rw [E,Lp.enorm_def,Lp.enorm_def,eLpNorm_congr_ae (gradient_ae hv h₁),eLpNorm_congr_ae h₂]

include hv hw h₁ h₂ in
/-- The classical second derivatives of the position and first derivatives of the velocity are
bounded by the extended norm D. -/
theorem second_bounds : eLpNorm (fun x => arr₂ (fderiv ℝ (fderiv ℝ v) x)) 2 volume +
    eLpNorm (fun x => arr (fderiv ℝ w x)) 2 volume ≤ D z :=
  add_le_add (second_le (weak_covector hv (gradient_ae hv h₁))) (first_le (weak_scalar hw h₂))

variable {g : Field} (hg : Initial.Inversion.Metric g)
include hg

include hv h₁ h₂ in
/-- `E_g(v,w) = ‖dv‖_{L²(g)} + ‖w‖_{L²(g)}`. -/
theorem metric_energy_eq : Eg g z =
    eLpNorm (fun x => length (field g x) (fderiv ℝ v x)) 2 (leafVolume (field g)) +
      eLpNorm w 2 (leafVolume (field g)) := by
  rw [Eg,oneNorm_congr (gradient_ae hv h₁),one_form hg,scalarNorm,volume_form hg,
    eLpNorm_congr_ae ((dV_ac g).ae_le h₂)]

/-- The entries `∂_i∂_jv - Γ^k_{ij}∂_kv` are those of the Hessian of the metric. -/
theorem hessian_array {F : Space → Gradient 3 ℂ} (hF : F =ᵐ[volume] fun x => arr (fderiv ℝ v x)) :
    ((fun x => arr₂ (fderiv ℝ (fderiv ℝ v) x)) - connection g F) =ᵐ[volume]
      fun x => arr₂ (hessian (field g) v x) := by
  filter_upwards [hF] with x hx
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  change fderiv ℝ (fderiv ℝ v) x (axis i) (axis j) -
    Initial.MetricCoefficients.Gamma_mul g x (F x) i j = _
  rw [hx,connection_form hg]
  rfl

include hv hw h₁ h₂ in
/-- The classical covariant Hessian of the position and the differential of the velocity are
bounded by the extended norm `D_g`, without comparison of the metric with the flat one. -/
theorem metric_second_bounds :
    eLpNorm (fun x => length₂ (field g x) (hessian (field g) v x)) 2 (leafVolume (field g)) +
      eLpNorm (fun x => length (field g x) (fderiv ℝ w x)) 2 (leafVolume (field g)) ≤ Dg g z := by
  have hF := gradient_ae hv h₁
  refine add_le_add ?_ ?_
  · rw [← two_form hg,← twoNorm_congr (hessian_array hg hF)]
    exact metricSecond_le (weak_covector hv hF)
  · rw [← one_form hg]
    exact metricFirst_le (weak_scalar hw h₂)

end Smooth

end Curvature.Strichartz.CapTrace
