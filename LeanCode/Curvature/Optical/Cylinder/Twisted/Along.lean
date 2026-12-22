import Curvature.Optical.Cylinder.Smooth
import Curvature.Optical.Cylinder.Twisted.Normal

/-!
# Second derivatives along the cylinder

For `st:first-optical:twisted` the pulled back connection has the
ambient curvature on two parameter directions. The derivative of the
normal along a moving section obeys the chain rule. Both hold up to
the time caps.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Transported.Along

open Chart (Lin curvatureOp curvatureOp_apply)

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The commutator of two derivatives along a map with boundary. -/
theorem cov_comm {s : Set P} {F W : P → E} {Γ : E → Lin E (Lin E E)} {z : P}
    (hs : UniqueDiffOn ℝ s) (hz : z ∈ s) (hc : z ∈ closure (interior s))
    (hF : ContDiffWithinAt ℝ ∞ F s z) (hW : ContDiffWithinAt ℝ ∞ W s z)
    (hΓ : DifferentiableAt ℝ Γ (F z)) (X Y : P) :
    cov s F Γ X (cov s F Γ Y W) z - cov s F Γ Y (cov s F Γ X W) z =
      curvatureOp Γ (F z) (tangent s F X z) (tangent s F Y z) (W z) := by
  have hu := hs z hz
  have hf : DifferentiableWithinAt ℝ F s z := hF.differentiableWithinAt (by simp)
  have hw : DifferentiableWithinAt ℝ W s z := hW.differentiableWithinAt (by simp)
  have hf₂ : DifferentiableWithinAt ℝ (fderivWithin ℝ F s) s z :=
    (hF.fderivWithin_right hs (m := ∞) (by simp) hz).differentiableWithinAt (by simp)
  have hw₂ : DifferentiableWithinAt ℝ (fderivWithin ℝ W s) s z :=
    (hW.fderivWithin_right hs (m := ∞) (by simp) hz).differentiableWithinAt (by simp)
  have hm : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    simp
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hsF := hF.isSymmSndFDerivWithinAt hm hs hc hz
  have hsW := hW.isSymmSndFDerivWithinAt hm hs hc hz
  have hg : DifferentiableWithinAt ℝ (Γ ∘ F) s z := hΓ.comp_differentiableWithinAt z hf
  have hgd : fderivWithin ℝ (Γ ∘ F) s z = (fderiv ℝ Γ (F z)).comp (fderivWithin ℝ F s z) := by
    rw [← fderivWithin_univ,fderivWithin_comp z hΓ.differentiableWithinAt hf (mapsTo_univ _ _) hu]
  have h (X Y : P) : cov s F Γ X (cov s F Γ Y W) z =
      fderivWithin ℝ (fderivWithin ℝ W s) s z X Y +
        (fderiv ℝ Γ (F z) (fderivWithin ℝ F s z X) (fderivWithin ℝ F s z Y) (W z) +
          Γ (F z) (fderivWithin ℝ (fderivWithin ℝ F s) s z X Y) (W z) +
          Γ (F z) (fderivWithin ℝ F s z Y) (fderivWithin ℝ W s z X)) +
        Γ (F z) (fderivWithin ℝ F s z X) (fderivWithin ℝ W s z Y +
          Γ (F z) (fderivWithin ℝ F s z Y) (W z)) := by
    have h₁ : DifferentiableWithinAt ℝ (fun y => fderivWithin ℝ W s y Y) s z :=
      hw₂.clm_apply (differentiableWithinAt_const _)
    have h₂ : DifferentiableWithinAt ℝ (fun y => (Γ ∘ F) y (fderivWithin ℝ F s y Y)) s z :=
      hg.clm_apply (hf₂.clm_apply (differentiableWithinAt_const _))
    have he : cov s F Γ Y W = fun y => fderivWithin ℝ W s y Y +
        (Γ ∘ F) y (fderivWithin ℝ F s y Y) (W y) := rfl
    rw [cov,he,fderivWithin_fun_add hu h₁ (h₂.clm_apply hw),add_apply,
      fderivWithin_clm_apply hu hw₂ (differentiableWithinAt_const _),
      fderivWithin_clm_apply hu h₂ hw,
      fderivWithin_clm_apply hu hg (hf₂.clm_apply (differentiableWithinAt_const _)),
      fderivWithin_clm_apply hu hf₂ (differentiableWithinAt_const _),hgd]
    simp only [fderivWithin_const_apply,add_apply,ContinuousLinearMap.comp_apply,zero_apply,
      map_zero,zero_add,ContinuousLinearMap.flip_apply,Function.comp_apply,tangent]
    abel
  rw [h,h,curvatureOp_apply,hsF X Y,hsW X Y]
  simp only [tangent,map_add]
  abel

end Curvature.Optical.Transported.Along

namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    {A : Data I g t u s u₀} {z : Base} {F : A.Section}

local notation "D" => domain s
local notation "R" => A.metric.toSmoothMetric.representative

set_option backward.isDefEq.respectTransparency false

theorem Regular.eventually_diff (hF : A.Regular F) (hz : z ∈ D) :
    ∀ᶠ y in 𝓝[D] z, DifferentiableWithinAt ℝ (A.components (A.Φ z) F) D y := by
  have h : ∀ᶠ y in 𝓝[D] z, ContDiffWithinAt ℝ 1 (A.components (A.Φ z) F) D y := by
    simpa only [insert_eq_of_mem hz] using ((hF z hz).of_le (m := 1) (by simp)).eventually (by simp)
  exact h.mono fun y hy => hy.differentiableWithinAt (by simp)

/-- Near one point the derivative is computed in its own chart. -/
theorem Regular.full_near (hF : A.Regular F) (hz : z ∈ D) (V : Base) :
    A.components (A.Φ z) (fun y => A.full F y V) =ᶠ[𝓝[D] z]
      Along.cov D (A.patch (A.Φ z)) (Chart.christoffel (R (A.Φ z))) V
        (A.components (A.Φ z) F) := by
  obtain ⟨U,hU⟩ := A.metric.toSmoothMetric.representative_spec (A.Φ z)
  have hp := A.patch_smooth hz hU.source
  filter_upwards [self_mem_nhdsWithin,A.near hz hU.source,
    hp.continuousWithinAt.eventually (hU.metric.isOpen.mem_nhds hU.mem),hF.eventually_diff hz]
    with y hy ha hw hf
  exact A.full_chart hy ⟨ha,hw,hU.metric,hU.agrees⟩ hf V

/-- The curvature of the pulled back tangent bundle on coordinate directions. -/
theorem Regular.full_comm (hF : A.Regular F) (hz : z ∈ D) (X Y : Base) :
    A.full (fun y => A.full F y Y) z X - A.full (fun y => A.full F y X) z Y =
      A.metric.mixed (A.Φ z) (A.push z X) (A.push z Y) (F z) := by
  obtain ⟨U,hU⟩ := A.metric.toSmoothMetric.representative_spec (A.Φ z)
  have h (V W : Base) : A.ambient (fun y => A.full F y W) z V =
      Along.cov D (A.patch (A.Φ z)) (Chart.christoffel (R (A.Φ z))) V
        (Along.cov D (A.patch (A.Φ z)) (Chart.christoffel (R (A.Φ z))) W
          (A.components (A.Φ z) F)) z := by
    have he := hF.full_near hz W
    rw [ambient,Along.cov,Along.cov,he.fderivWithin_eq_of_mem hz,he.eq_of_nhdsWithin hz]
  have hΓ : DifferentiableAt ℝ (Chart.christoffel (R (A.Φ z))) (A.patch (A.Φ z) z) :=
    (hU.metric.smooth_christoffel.contDiffAt (hU.metric.isOpen.mem_nhds hU.mem)).differentiableAt
      (by simp)
  rw [Data.full,Data.full,← map_sub,h,h,Along.cov_comm (ClosedData.unique A.time.1) hz (A.along hz).acc
    (A.patch_smooth hz hU.source) (hF z hz) hΓ,A.patch_deriv hz hU.source,
    A.patch_deriv hz hU.source]
  rfl

/-- Leibniz rule for a finite combination of smooth sections. -/
theorem full_combination {ι : Type*} [Fintype ι] {c : ι → Base → ℝ} {Y : ι → A.Section}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) D) (hY : ∀ i, A.Regular (Y i)) (hz : z ∈ D) (V : Base) :
    A.full (fun y => ∑ i, c i y • Y i y) z V =
      ∑ i, (fderivWithin ℝ (c i) D z V • Y i z + c i z • A.full (Y i) z V) := by
  classical
  have hs (i) : DifferentiableWithinAt ℝ (c i) D z := (hc i z hz).differentiableWithinAt (by simp)
  have hr (i) := ((hY i).smul (hc i)).diff hz
  have hf : A.full (fun y => ∑ i, c i y • Y i y) z V = ∑ i, A.full (fun y => c i y • Y i y) z V := by
    have he : A.components (A.Φ z) (fun y => ∑ i, c i y • Y i y) =
        fun y => ∑ i, A.components (A.Φ z) (fun y => c i y • Y i y) y :=
      funext fun _ => map_sum _ _ _
    simp only [Data.full]
    rw [← map_sum]
    congr 1
    rw [ambient,he,Along.cov,fderivWithin_fun_sum (A.unique hz) fun i _ => hr i]
    simp only [ambient,Along.cov,sum_apply,map_sum,Finset.sum_add_distrib]
  rw [hf]
  exact Finset.sum_congr rfl fun i _ => A.full_smul hz ((hY i).diff hz) (hs i) V

section Frame

variable (C : Connection.Setting I g t)

def coeff (F : A.Section) (a : Fin 4) (y : Base) := (C.frame (A.Φ y)).repr (F y) a

theorem coeff_smooth (hF : A.Regular F) (a : Fin 4) : ContDiffOn ℝ ∞ (coeff C F a) D := by
  have h := hF.pair (A.regular_restrict (C.smooth a))
  refine (contDiffOn_const (c := Connection.sign a)).mul h |>.congr fun y _ => ?_
  exact C.coord (A.Φ y) (F y) a

theorem coeff_sum (F : A.Section) (y : Base) :
    F y = ∑ a, coeff C F a y • C.e a (A.Φ y) := ((C.frame (A.Φ y)).sum_repr (F y)).symm

/-- Differentiate a normal derivative whose direction is any smooth section. -/
theorem Regular.full_normal (hF : A.Regular F) (hz : z ∈ D) (V : Base) :
    A.full (fun y => A.metric.vectorDerivative A.T (A.Φ y) (F y)) z V =
      C.normalSecond (A.Φ z) (A.push z V) (F z) +
        A.metric.vectorDerivative A.T (A.Φ z) (A.full F z V) := by
  have hc := coeff_smooth C hF
  let W (a : Fin 4) (q : M) := A.metric.vectorDerivative A.T q (C.e a q)
  have hW (a) : SmoothField I (W a) :=
    A.metric.smooth_vectorDerivative A.atlas (C.smooth a) A.T_smooth
  have h₁ : (fun y => A.metric.vectorDerivative A.T (A.Φ y) (F y)) = fun y =>
      ∑ a, coeff C F a y • A.restrict (W a) y := by
    funext y
    conv_lhs => rw [coeff_sum C F y]
    simp only [map_sum,map_smul]
    rfl
  have h₂ : A.full F z V = A.full (fun y => ∑ a, coeff C F a y • A.restrict (C.e a) y) z V :=
    congrArg (fun G : A.Section => A.full G z V) (funext fun y => coeff_sum C F y)
  rw [h₁,full_combination hc (fun a => A.regular_restrict (hW a)) hz,h₂,
    full_combination (Y := fun a => A.restrict (C.e a)) hc (fun a => A.regular_restrict (C.smooth a))
      hz,C.normalSecond_apply]
  have hE (a : Fin 4) : A.full (A.restrict (C.e a)) z V =
      A.metric.vectorDerivative (C.e a) (A.Φ z) (A.push z V) := A.full_restrict (C.smooth a) hz V
  simp only [map_sum,map_add,map_smul,← Finset.sum_add_distrib,A.full_restrict (hW _) hz,hE]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = coeff C F a z • (A.metric.vectorDerivative (W a) (A.Φ z) (A.push z V) -
      A.metric.vectorDerivative A.T (A.Φ z) (A.metric.vectorDerivative (C.e a) (A.Φ z)
        (A.push z V))) + _
  rw [smul_sub]
  change _ • W a (A.Φ z) + _ = _ + (_ • W a (A.Φ z) + _)
  abel

end Frame
end Curvature.Optical.Cylinder.Data
