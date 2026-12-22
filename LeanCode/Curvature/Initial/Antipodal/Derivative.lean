import Curvature.Initial.Antipodal.Basic

/-!
# Differentiating the main operator

The error amplitudes act only on the radial multiple of the input.
All coordinate identities hold before passing to spatial L² classes.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Manifold
noncomputable section

namespace Curvature.Initial.Antipodal
open Angular (Sphere Space)
open ScalarAssembly
open Bounds (D)
open Inversion (Seed p)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)
open Differentiate (unit radial partialX integrand)
open Sobolev (axis)

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (ha : A1 u R₀)

theorem M_eq (f : D) : a.M plus f = Differentiate.T (p u plus) (fun _ => 1) f.val :=
  Bounds.scalar _ _ _

theorem M_smooth (f : D) : ContDiff ℝ ∞ (a.M plus f) := by
  obtain ⟨R,hR,hs⟩ := f.property
  rw [M_eq]
  exact Differentiate.smooth (a.signed plus).smooth contMDiff_const hR (Lp.memLp f.val) hs

theorem defect_apply (j : Fin 3) (z : Space × Sphere) :
    defect u j z = ((partialX j (p u plus) z : ℝ) : ℂ) - (z.2.val j : ℂ) := by
  have he : Inversion.q u plus z j = partialX j (p u plus) z := by
    have hh := Optical.NormalData.column_apply (Optical.Dx (p u plus) z.2 z.1) (axis j)
    rw [Sobolev.axis,EuclideanSpace.inner_single_right] at hh
    simpa [Inversion.q,partialX,Optical.Dx,Sobolev.axis] using hh
  rw [defect,Bounds.r,PiLp.sub_apply,he,Complex.ofReal_sub]

namespace Window
variable (W : Window) (v : W.X)

theorem coord_mem (j : Fin 3) : MemLp (fun ξ : Space => (ξ j : ℂ) * (W.input v).val ξ) 2 volume := by
  refine (W.radial_mem v).mono
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j)).aestronglyMeasurable.mul
      (Lp.memLp _).1) (.of_forall fun ξ => ?_)
  rw [Differentiate.radial,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le ξ j) (norm_nonneg _)

def coord (j : Fin 3) : D :=
  ⟨(W.coord_mem v j).toLp _,W.R,W.positive,by
    filter_upwards [(W.coord_mem v j).coeFn_toLp,W.support v] with ξ he hs hx
    rw [he,hs hx,mul_zero]⟩

theorem coord_ae (j : Fin 3) :
    ⇑(W.coord v j).val =ᵐ[volume] fun ξ => (ξ j : ℂ) * (W.input v).val ξ :=
  (W.coord_mem v j).coeFn_toLp

theorem shift (e : Space) (t : ℝ) {v' : W.X}
    (hv' : ⇑v'.val =ᵐ[volume] fun ξ => ((⟪e,ξ⟫_ℝ - t : ℝ) : ℂ) * v.val ξ) :
    ∑ j, (e j : ℂ) • W.coord v j = W.input v' + (t : ℂ) • W.input v := by
  apply Subtype.ext
  apply Lp.ext
  rw [Submodule.coe_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun j => W.coord_ae v j),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (e j : ℂ) (W.coord v j).val),
    Lp.coeFn_add v'.val ((t : ℂ) • v.val),Lp.coeFn_smul (t : ℂ) v.val,hv']
    with ξ he hc h₁ h₂ h₃
  change (∑ j, ((e j : ℂ) • (W.coord v j).val : FIO.Scalar) ξ) =
    (v'.val + (t : ℂ) • v.val : FIO.Scalar) ξ
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃]
  simp only [hc,he,Pi.smul_apply,smul_eq_mul,← mul_assoc,← Finset.sum_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Complex.ofReal_sub,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,mul_comm (ξ _ : ℂ)]
  change _ * v.val ξ = _
  ring

theorem leading_eq (j : Fin 3) (x : Space) :
    Differentiate.T (p u plus) (Differentiate.leading (p u plus) (fun _ => 1) j)
        (Differentiate.radial (W.input v).val) x =
      a.M plus (W.coord v j) x + a.T plus (defect_bounded a ha j) (W.input (W.radial v)) x := by
  have hm := (a.signed plus).smooth.continuous.measurable
  change _ = Bounds.integral (p u plus) (fun _ => (1:ℂ)) (W.coord v j).val x +
    Bounds.integral (p u plus) (defect u j) (W.input (W.radial v)).val x
  rw [Differentiate.T,Bounds.integral,Bounds.integral,← smul_add,← integral_add
    (Bounds.section_integrable hm (b := fun _ => (1:ℂ)) Symbol.one.bounded (W.coord v j) x)
    (Bounds.section_integrable hm (defect_bounded a ha j) (W.input (W.radial v)) x)]
  apply congrArg (Differentiate.normalization • ·)
  apply integral_congr_ae
  filter_upwards [W.coord_ae v j,W.radial_ae v,Measure.ae_ne volume (0:Space)] with ξ hc hr hz
  have hu : (‖ξ‖:ℂ) * ((unit ξ).val j : ℂ) = (ξ j : ℂ) := by
    rw [Differentiate.unit_apply hz,PiLp.smul_apply,smul_eq_mul,← Complex.ofReal_mul,
      mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
  simp only [integrand,Bounds.kernel,if_neg hz,Differentiate.leading,
    hc,hr,Differentiate.radial,smul_eq_mul,defect_apply]
  rw [← hu]
  ring

theorem partial_eq (j : Fin 3) (x : Space) :
    fderiv ℝ (a.M plus (W.input v)) x (axis j) =
      Complex.I * (a.M plus (W.coord v j) x +
        a.T plus (defect_bounded a ha j) (W.input (W.radial v)) x) := by
  rw [M_eq,Differentiate.derivative (a.signed plus).smooth contMDiff_const
    (Lp.memLp _) (W.support v),leading_eq a ha W v]
  have hz : partialX j (fun _ : Space × Sphere => (1:ℂ)) = fun _ => 0 := by
    funext z
    simp [partialX]
  rw [hz]
  simp [Differentiate.T,integrand]

end Window
end Curvature.Initial.Antipodal
