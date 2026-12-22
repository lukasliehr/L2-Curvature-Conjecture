import Curvature.Optical.Cylinder.Koszul

/-!
# The Levi-Civita connection of the cylinder metric

For `st:first-optical:cylinder`(b) derive the Koszul formula for the
positive metric h within the closed slab and evaluate the derivative
of the unit generator. Its normal and section parts use only the
first variation of the section metric and the lapse gradient.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base}

local notation "D" => domain s

set_option backward.isDefEq.respectTransparency false

theorem h_smooth : ContDiffOn ℝ ∞ A.h D :=
  (ClosedData.productForm_smooth A.n_smooth A.γ_smooth).add
    ((contDiffOn_const.mul (A.n_smooth.pow 2)).smul contDiffOn_const)

theorem h_diff (hz : z ∈ D) : DifferentiableWithinAt ℝ A.h D z :=
  (A.h_smooth z hz).differentiableWithinAt (by simp)

theorem dh_apply (hz : z ∈ D) (V Y Z : Base) :
    fderivWithin ℝ A.h D z V Y Z =
      2 * A.n z * fderivWithin ℝ A.n D z V * Y.1 * Z.1 + fderivWithin ℝ A.γ D z V Y.2 Z.2 := by
  have h := A.h_diff hz
  have hu := A.unique hz
  have h₁ : fderivWithin ℝ (fun y => A.h y Y Z) D z V = fderivWithin ℝ A.h D z V Y Z := by
    rw [fderivWithin_clm_apply hu (h.clm_apply (differentiableWithinAt_const _))
      (differentiableWithinAt_const _),fderivWithin_clm_apply hu h
      (differentiableWithinAt_const _)]
    simp
  have hn := A.n_diff hz
  have hg : DifferentiableWithinAt ℝ (fun y => A.γ y Y.2 Z.2) D z :=
    ((A.γ_diff hz).clm_apply (differentiableWithinAt_const _)).clm_apply
      (differentiableWithinAt_const _)
  rw [← h₁,← A.dγ_apply hz,show (fun y => A.h y Y Z) = fun y =>
    A.n y ^ 2 * Y.1 * Z.1 + A.γ y Y.2 Z.2 from funext fun y => A.h_apply y Y Z]
  have hd := ((((hn.hasFDerivWithinAt.pow 2).mul_const Y.1).mul_const Z.1).fun_add
    hg.hasFDerivWithinAt).fderivWithin hu
  rw [hd]
  simp only [add_apply,smul_apply,smul_eq_mul]
  norm_num
  ring

theorem h_invertible (hz : z ∈ D) : (A.h z).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro v w he
  by_contra hn
  have hp := A.h_pos hz (v-w) (sub_ne_zero.mpr hn)
  rw [map_sub (A.h z),he,sub_self,zero_apply] at hp
  exact lt_irrefl _ hp

theorem Γ_pair (hz : z ∈ D) (V Y Z : Base) :
    2 * A.h z (A.Γ z V Y) Z = fderivWithin ℝ A.h D z V Y Z +
      fderivWithin ℝ A.h D z Y V Z - fderivWithin ℝ A.h D z Z V Y := by
  have h : A.h z (A.Γ z V Y) Z = Chart.koszul (fderivWithin ℝ A.h D z) V Y Z := by
    change A.h z ((A.h z).inverse (Chart.koszul (fderivWithin ℝ A.h D z) V Y)) Z = _
    rw [(A.h_invertible hz).self_apply_inverse]
  rw [h,Chart.koszul_apply]
  ring

theorem h_ext (hz : z ∈ D) {Y Z : Base} (h : ∀ W, A.h z Y W = A.h z Z W) : Y = Z :=
  (A.h_invertible hz).injective (ContinuousLinearMap.ext h)

theorem generator_deriv (hz : z ∈ D) (V : Base) :
    fderivWithin ℝ A.generator D z V = (-(fderivWithin ℝ A.n D z V) / A.n z ^ 2,0) := by
  have hn := (hasDerivAt_inv (A.n_pos z).ne').comp_hasFDerivWithinAt z (A.n_diff hz).hasFDerivWithinAt
  have hd := (hn.prodMk (hasFDerivWithinAt_const (0:X) z D)).fderivWithin (A.unique hz)
  refine (DFunLike.congr_fun hd V).trans (Prod.ext ?_ rfl)
  change -(A.n z ^ 2)⁻¹ * fderivWithin ℝ A.n D z V = _
  rw [div_eq_mul_inv]
  ring

theorem dn_screen (hz : z ∈ D) (w : X) :
    fderivWithin ℝ A.n D z (0,w) = A.n z * A.v z w := by
  have hs : SmoothScalar I (lapse I g t) := A.metric.toSmoothMetric.smooth_lapse A.clock A.timelike
  have hc := mfderiv_comp_mfderivWithin z (hs.mdifferentiable (A.Φ z))
    ((A.smooth z hz).mdifferentiableWithinAt (by simp)) (A.unique hz).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hc
  have h : fderivWithin ℝ A.n D z (0,w) = mvfderiv I (lapse I g t) (A.Φ z) (A.lift z w) :=
    DFunLike.congr_fun hc (0,w)
  have hl := hs.log_deriv (A.Φ z) (A.n_pos z) (A.lift z w)
  rw [h,v]
  change _ = A.n z * mvfderiv I (fun q => Real.log (lapse I g t q)) (A.Φ z) (A.lift z w)
  rw [hl,mul_inv_cancel_left₀ (A.n_pos z).ne']

/-- Both components of the cylinder derivative of the unit generator. -/
theorem generator_pair (hz : z ∈ D) (V Z : Base) :
    A.h z (A.nabla A.generator z V) Z = A.χ z V.2 Z.2 - V.1 * A.n z * A.v z Z.2 := by
  have hn := (A.n_pos z).ne'
  have h := A.Γ_pair hz V (A.generator z) Z
  have hg : A.generator z = (A.n z)⁻¹ • ((1,0) : Base) := by simp [generator,Prod.smul_mk]
  have ht : fderivWithin ℝ A.γ D z (A.generator z) V.2 Z.2 = 2 * A.χ z V.2 Z.2 := by
    rw [hg,map_smul,smul_apply,smul_apply,A.γ_time hz,smul_eq_mul]
    field_simp
  have hZ : fderivWithin ℝ A.n D z Z =
      Z.1 * fderivWithin ℝ A.n D z (1,0) + A.n z * A.v z Z.2 := by
    rw [← A.dn_screen hz,← smul_eq_mul Z.1,← map_smul,← map_add]
    simp [Prod.smul_mk]
  have hG : fderivWithin ℝ A.n D z (A.generator z) =
      (A.n z)⁻¹ * fderivWithin ℝ A.n D z (1,0) := by rw [hg,map_smul,smul_eq_mul]
  rw [A.dh_apply hz,A.dh_apply hz,A.dh_apply hz,ht,hZ,hG] at h
  simp only [show (A.generator z).1 = (A.n z)⁻¹ from rfl,show (A.generator z).2 = 0 from rfl,
    map_zero,zero_apply,add_zero] at h
  rw [nabla,map_add,add_apply,A.generator_deriv hz,A.h_apply]
  simp only [map_zero,zero_apply,add_zero]
  field_simp at h ⊢
  linear_combination h

end Curvature.Optical.Cylinder.Data
