import Curvature.Optical.Planar.Bands
import Curvature.Sharp.IntegratedProduct
import Curvature.Sharp.IntegratedDerivative
import Curvature.Sharp.Lists

/-!
# Scalar primitives on the original rays

Reconstruction of a slab input in the common negative space yields
its given L² class by injectivity. This identifies the scalar bounds
with the actual pointwise time integrals used for lists.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Planar.Euclidean

open Sharp (X Cutoff slab time primitive)
open Sobolev (L2Class Hs)
open Fourier.ProductL2 (slice)

variable {T : ℝ} (C : Cutoff)

structure Scalar (T : ℝ) (f : ℝ × X → ℂ) (A : ℝ≥0∞) : Prop where
  rays : ∀ᵐ x ∂volume, Integrable (fun s => f (s,x)) (time T)
  path : ∃ U : Sharp.Path T, (∀ t : Icc 0 T, ⇑(U t) =ᵐ[volume]
    fun x => primitive T f (t.val,x)) ∧ Sharp.B C (Sharp.pathData U) ≤ A

variable {C} {A B : ℝ≥0∞} {f g : ℝ × X → ℂ}

theorem Scalar.mono (h : Scalar C T f A) (hab : A ≤ B) : Scalar C T f B := by
  obtain ⟨U,hu,hU⟩ := h.path
  exact ⟨h.rays,U,hu,hU.trans hab⟩

theorem Scalar.congr (h : Scalar C T f A) (he : f =ᵐ[slab T] g) : Scalar C T g A := by
  obtain ⟨U,hu,hU⟩ := h.path
  refine ⟨?_,U,fun t => (hu t).trans ((Sharp.primitive_congr he).mono fun _ hh => hh t.val),hU⟩
  filter_upwards [h.rays,Sharp.ae_rays he] with x hx hx'
  exact hx.congr hx'

variable (C)

theorem scalar_derivative (u w : Sharp.Energy T ℂ) :
    Scalar C T (u.dt * w.v) (ENNReal.ofReal Sharp.IntegratedDerivative.cost *
      ENNReal.ofReal u.E * ENNReal.ofReal w.E) :=
  ⟨(Sharp.IntegratedDerivative.integrable_joint u w).prod_left_ae,
    Sharp.IntegratedDerivative.total C u w,Sharp.IntegratedDerivative.total_primitive C u w,
    (Sharp.IntegratedDerivative.total_B C u w).trans_le
      (Sharp.IntegratedDerivative.sum_bound C u w)⟩

theorem slab_unique {g : Sharp.SlabL2 T} {h : ℝ × X → ℂ}
    (hh : MemLp h 2 (slab T))
    (he : ∀ᵐ t ∂time T, Sharp.l2 ℂ (slice volume g t) = Sharp.l2 ℂ (slice volume h t)) :
    ⇑g =ᵐ[slab T] h := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  have hj : Function.Injective (Sharp.l2 ℂ) :=
    (Hs.lower_injective (by norm_num : (-2:ℝ) ≤ 0)).comp (Hs.zeroEquiv 2 ℂ).symm.injective
  have h' : g = hh.toLp h := by
    apply (Sharp.IntegratedProduct.joint T).symm.injective
    apply Lp.ext
    have h' : slice volume g =ᵐ[time T] slice volume h := he.mono fun _ ht => hj ht
    exact (Fourier.ProductL2.toSlices_apply g).trans (h'.trans
      (Fourier.ProductL2.toSlices_toLp hh).symm)
  rw [h']
  exact hh.coeFn_toLp

def multiplierCost := 3 * Sharp.kernelConstant 1 ^ 2

theorem multiplierCost_pos : 0 < multiplierCost := by
  have := Sharp.kernelConstant_pos 1
  unfold multiplierCost
  positivity

theorem scalar_multiplier (hT : 0 < T) {v h : ℝ × X → ℂ} {g : ℝ × X → Sharp.PlaneGradient}
    (hv : Sharp.HasM T v g) (hh : MemLp h 2 (slab T)) (hf : Bands.fourier C 2 T h < ⊤) :
    Scalar C T (v*h) (ENNReal.ofReal multiplierCost *
      (eLpNorm g 2 (slab T) + Sharp.Q T v) * Bands.fourier C 2 T h) := by
  have hm := (Sharp.tx_two hh.1).trans_lt hh.2
  let H := Sharp.fromL2 (by norm_num : (1:ℝ≥0∞) ≤ 2) hh.1 hm
  have he : ⇑H =ᵐ[time T] fun t => Sharp.l2 ℂ (slice volume h t) := Sharp.fromL2_ae _ _ _
  have hb : Sharp.P C H = Bands.fourier C 2 T h := (Bands.fourier_eq C 2 he).symm
  let V := Sharp.Multiplier.ofMem hv
  obtain ⟨u,hu,_,ha,hb'⟩ := Sharp.integrated_product C hT V H (hb.trans_lt hf)
  have he' : ⇑u =ᵐ[slab T] h := by
    refine slab_unique hh ?_
    filter_upwards [hu,he] with t ht ht' using ht.trans ht'
  have hprod : V.product u =ᵐ[slab T] v*h := (Sharp.Multiplier.ofMem_val hv).mul he'
  have hv' : V.M = eLpNorm g 2 (slab T) + Sharp.Q T v := Sharp.Multiplier.ofMem_size hv
  rw [hb,hv'] at hb'
  rw [multiplierCost,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  refine Scalar.congr (f := V.product u) ⟨?_,V.action u,fun t => ?_,hb'⟩ hprod
  · exact (V.ray_finite u).mono fun _ hx => Sharp.ray_integrable (V.product_measurable u) hx
  · exact (ha t).trans ((V.ray_finite u).mono fun _ hx => (Sharp.primitive_eq hx t.val).symm)

end Curvature.Optical.Planar.Euclidean
