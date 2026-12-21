import Curvature.Weighted.ScalarWeak
import Curvature.Calculus.InteriorBootstrap

/-!
# Smooth scalar solutions in coordinates

For `st:weighted-elliptic-b:smooth`, use the weak integral identity
and the smooth positive coefficient √det(g) g⁻¹. The interior
bootstrap is available on an arbitrary open spatial domain.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Geometric
open RicciCoordinates (Mat density)
open Curvature.Elliptic.DifferenceQuotient (WeakDivergence applyField divergence matrixAction
  coord_entry coord_smoothOn)
open Sobolev (testD testD_cons testD_nil axis)

def densityInverse (g : X → Mat 3) (x : X) := density g x • (g x)⁻¹

namespace Metric
variable {Ω : Region} {g : X → Mat 3} {V u v f : X → ℝ} (hg : Metric Ω g)
include hg

theorem densityInverse_smooth : ContDiffOn ℝ ∞ (densityInverse g) Ω :=
  hg.density_smooth.smul (matrix_inverse Ω.isOpen (by simp) hg.smooth
    (fun _ hx => (hg.positive _ hx).det_pos.ne')).1

theorem densityInverse_pos (x : X) (hx : x ∈ Ω) : (densityInverse g x).PosDef :=
  (hg.positive x hx).inv.smul (hg.one.density_pos hx)

theorem divergence_equation (hu : LocalSobolev Ω 2 u)
    (he : operator Ω g V u =ᵐ[measure Ω g] f) :
    WeakDivergence Ω (applyField (densityInverse g) (gradient Ω u))
      (fun x => density g x * V x * u x + -(density g x * f x)) := by
  intro φ
  have hh := hg.parts hu φ
  rw [hg.integral,hg.integral] at hh
  refine Eq.trans ?_ ((neg_eq_iff_eq_neg.mp hh.symm).trans (congrArg Neg.neg ?_))
  · apply setIntegral_congr_fun Ω.isOpen.measurableSet
    intro x hx
    dsimp only
    rw [real_inner_comm,← hg.row_pair u φ hx]
    simp only [PiLp.inner_apply,Real.inner_apply,testD_cons,testD_nil,smul_eq_mul]
    rfl
  · apply integral_congr_ae
    filter_upwards [hg.ae_iff.mp he] with x hx
    rw [← hx,operator]
    ring

theorem laplace_density (hv : ContDiffOn ℝ ∞ v Ω) {x : X} (hx : x ∈ Ω) :
    RicciCoordinates.laplace g v x = (density g x)⁻¹ *
      divergence (Curvature.Elliptic.DifferenceQuotient.flux (densityInverse g) v) x := by
  let F := Curvature.Elliptic.DifferenceQuotient.flux (densityInverse g) v
  have hh : ContDiffOn ℝ ∞ (Curvature.Elliptic.DifferenceQuotient.gradient v) Ω :=
    (contDiffOn_piLp 2).mpr fun i => coord_smoothOn hv i
  have hf : ContDiffOn ℝ ∞ F Ω :=
    ((matrixAction 3).contDiff.comp_contDiffOn hg.densityInverse_smooth).clm_apply hh
  rw [RicciCoordinates.laplace,divergence]
  apply congrArg ((density g x)⁻¹ * ·)
  exact Finset.sum_congr rfl fun i _ =>
    coord_entry ((hf.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)) i i

theorem smooth_solution (hV : ContDiffOn ℝ ∞ V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : LocalSobolev Ω 2 u) (he : operator Ω g V u =ᵐ[measure Ω g] f) :
    ∃ v, ContDiffOn ℝ ∞ v Ω ∧ v =ᵐ[vol Ω] u ∧
      (∀ x ∈ Ω, -RicciCoordinates.laplace g v x + V x * v x = f x) ∧
      ∀ w, ContDiffOn ℝ ∞ w Ω → w =ᵐ[vol Ω] u → EqOn w v Ω := by
  obtain ⟨v,hv,he',hh,huniq⟩ := Calculus.InteriorBootstrap.interior_bootstrap
    hg.densityInverse_smooth hg.densityInverse_pos (hg.density_smooth.mul hV)
    (hg.density_smooth.mul hf).neg (hu.of_le (by decide)) (hg.divergence_equation hu he)
  refine ⟨v,hv,he',fun x hx => ?_,huniq⟩
  rw [hg.laplace_density hv hx,hh x hx]
  have hρ := (hg.one.density_pos hx).ne'
  field_simp
  ring

end Metric
end Curvature.Weighted.Geometric
