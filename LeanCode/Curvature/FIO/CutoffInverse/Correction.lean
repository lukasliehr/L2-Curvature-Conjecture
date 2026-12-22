import Curvature.FIO.CutoffInverse.Kernel

/-!
# The correction operator and its orthonormal sum

For `sc:fio:actual-inverse`, represent the finite cutoff correction
by the row inner product on all of spectral L². Apply Bessel's
inequality at each physical point before integrating, keeping the
exact coefficient and allowing the compact set to have zero volume.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.CutoffInverse
open Branch (Data Sign)
open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Sobolev (pairing l2_norm_sq l2_sq_integrable)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (n : ℕ+)

def value (f : Scalar) (x : X) := pairing ℂ f (row d σ n x)

theorem representation (f : Scalar) (x : X) :
    Integrable (fun ξ => kernel d σ n x ξ * f ξ) ∧
    value d σ n f x = ∫ ξ, kernel d σ n x ξ * f ξ := by
  have he : (fun ξ => f ξ * star (row d σ n x ξ)) =ᵐ[volume]
      (fun ξ => kernel d σ n x ξ * f ξ) := by
    filter_upwards [row_ae d σ n x] with ξ h
    rw [h,star_star,mul_comm]
  refine ⟨Integrable.congr ?_ he,?_⟩
  · have hh := L2.integrable_inner (𝕜 := ℂ) (row d σ n x) f
    simpa only [RCLike.inner_apply] using! hh
  exact (pairing_integral ..).trans (integral_congr_ae he)

theorem value_measurable (f : Scalar) : Measurable (value d σ n f) := by
  rw [funext fun x => (representation d σ n f x).2]
  have hm : Measurable (fun z : X × X => kernel d σ n z.1 z.2 * f z.2) :=
    (measurable d σ n).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem value_sq (f : Scalar) (x : X) :
    ‖value d σ n f x‖^2 ≤ envelope d n x * ‖f‖^2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (row d σ n x) f) 2
  rw [mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (row_sq d σ n x) (sq_nonneg _))

theorem value_mem (f : Scalar) : MemLp (value d σ n f) 2 volume := by
  have hm := (value_measurable d σ n f).aestronglyMeasurable (μ := volume)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ((envelope_integrable d n).mul_const (‖f‖^2)).mono'
    (hm.norm.pow 2) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact value_sq d σ n f x

def correction (f : Scalar) : Scalar := (value_mem d σ n f).toLp _

theorem correction_ae (f : Scalar) : ⇑(correction d σ n f) =ᵐ[volume] value d σ n f :=
  (value_mem d σ n f).coeFn_toLp

theorem correction_sq (f : Scalar) :
    ‖correction d σ n f‖^2 ≤ cost d n * ‖f‖^2 := by
  rw [l2_norm_sq,← envelope_integral,← integral_mul_const]
  refine integral_mono_ae (l2_sq_integrable _) ((envelope_integrable d n).mul_const _) ?_
  filter_upwards [correction_ae d σ n f] with x hx
  rw [hx]
  exact value_sq d σ n f x

def operator : Scalar →L[ℂ] Scalar := by
  let A : Scalar →ₗ[ℂ] Scalar := {
    toFun := correction d σ n
    map_add' f g := by
      apply Lp.ext
      refine (correction_ae d σ n (f+g)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
      filter_upwards [correction_ae d σ n f,correction_ae d σ n g] with x hx hy
      rw [Pi.add_apply,hx,hy,value,pairing,inner_add_right]
      rfl
    map_smul' c f := by
      apply Lp.ext
      refine (correction_ae d σ n (c • f)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
      filter_upwards [correction_ae d σ n f] with x hx
      rw [Pi.smul_apply,hx,value,Sobolev.pairing_smul]
      rfl }
  apply A.mkContinuous (√(cost d n))
  intro f
  apply le_of_sq_le_sq _ (by positivity)
  have hc : 0 ≤ cost d n := by unfold cost; positivity
  rw [mul_pow,Real.sq_sqrt hc]
  exact correction_sq d σ n f

theorem operator_ae (f : Scalar) : ⇑(operator d σ n f) =ᵐ[volume] value d σ n f :=
  correction_ae d σ n f

theorem orthonormal_sum {ι : Type*} (s : Finset ι) {u : ι → Scalar} (hu : Orthonormal ℂ u) :
    (∑ j ∈ s, ‖operator d σ n (u j)‖^2) ≤ cost d n := by
  simp_rw [l2_norm_sq]
  rw [← integral_finsetSum _ (fun j _ => l2_sq_integrable _),← envelope_integral]
  refine integral_mono_ae (integrable_finsetSum _ (fun j _ => l2_sq_integrable _))
    (envelope_integrable d n) ?_
  have he : ∀ᵐ x ∂volume, ∀ j ∈ s, operator d σ n (u j) x = value d σ n (u j) x :=
    (ae_all_iff.mpr fun j : s => operator_ae d σ n (u j.val)).mono
      fun _ hh j hj => hh ⟨j,hj⟩
  filter_upwards [he] with x hx
  refine le_trans (le_of_eq ?_)
    ((hu.sum_inner_products_le (s := s) (row d σ n x)).trans (row_sq d σ n x))
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hx j hj,value,pairing,norm_inner_symm]

end Curvature.FIO.CutoffInverse
