import Curvature.Sharp.SingleBlock.Integrate
import Curvature.Sharp.Kernels.Blocks
import Curvature.Sharp.Resolution.Finite

/-!
# Testing one projected ray integral

The fixed spatial test is conjugated before applying the bilinear
integration by parts formula. Fubini uses the integrability
deduced from the mixed bound on the multiplier.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate Topology
noncomputable section

namespace Curvature.Sharp.SingleBlock
open Sobolev (L2Class)

variable {T : ℝ} {v u : ℝ × X → ℂ} {g : ℝ × X → PlaneGradient} {w : X → ℂ}

theorem product_integrable (hv : HasM T v g) (hu : MemLp u 2 (slab T)) (hw : MemLp w 2 volume) :
    Integrable (product v u (fixed w)) (slab T) := by
  refine (triple_Q hv.measurable hv.finite hu hw).1.mono'
    ((hv.measurable.mul hu.1).mul hw.1.comp_snd) ?_
  filter_upwards with z
  rw [product,norm_mul,norm_mul]
  exact le_rfl

theorem form_pairing (U : Multiplier T) (h : SlabL2 T) (t : Icc 0 T) (w : L2Class 2 ℂ) :
    (∫ x, U.path h t x * w x) = form T t.val U.val h (fixed w) := by
  let f := product U.val h (fixed w)
  have he : Integrable f (slab T) := product_integrable U.property (Lp.memLp h) (Lp.memLp w)
  have hi : Integrable f (((time T).restrict (Icc 0 t.val)).prod volume) :=
    he.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [form,← integral_prod f hi,integral_prod_symm f hi]
  refine integral_congr_ae ?_
  filter_upwards [U.path_ae h t] with x hx
  rw [hx,← integral_mul_const]
  rfl

theorem duality (C : Cutoff) (U : Multiplier T) (h : SlabL2 T) (t : Icc 0 T)
    (k : ℕ) (z : L2Class 2 ℂ) :
    ⟪z,project C k (U.path h t)⟫_ℂ =
      form T t.val U.val h (fixed ⇑(star (project C k z))) := by
  have he : ⟪project C k z,U.path h t⟫_ℂ = ⟪z,project C k (U.path h t)⟫_ℂ :=
    (project_selfAdjoint (E := ℂ) C k).isSymmetric z _
  rw [← form_pairing,← he,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star (project C k z)] with x hx
  rw [hx,RCLike.inner_apply]
  rfl

end Curvature.Sharp.SingleBlock
