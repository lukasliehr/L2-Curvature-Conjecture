import Curvature.Restart.WeightedData.Time
import Curvature.Restart.WeightedData.Flux

/-!
# Scalar derivative of the full density

The metric, its spatial first derivatives and the second form
have the same three lower-order blocks as the weighted norm.
The terms involving a divergence will be integrated separately.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def lowRate (g k : ℝ → X → Mat) (m : X → ℝ) (t : ℝ) (x : X) :=
  (∑ i, ∑ j, 2 * (ζ m x * ((weight x)⁻¹ * (g t x i j - I i j))) *
    (ζ m x * ((weight x)⁻¹ * derivWithin (fun s => g s x i j) (Ici 0) t))) +
  (∑ p, ∑ i, ∑ j, 2 * (ζ m x * K (g t) p i j x) *
    (ζ m x * derivWithin (fun s => K (g s) p i j x) (Ici 0) t)) +
  ∑ i, ∑ j, 2 * (ζ m x * k t x i j) *
    (ζ m x * derivWithin (fun s => k s x i j) (Ici 0) t)

def coeffRate (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  m x ^ 2 * (coefficientK (g x)⁻¹ (metricRate g k n x) (Karray k x) +
    coefficientH (g x)⁻¹ (metricRate g k n x) (Harray g x))

def forcingRate (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  m x ^ 2 * (2 * pairK (g x)⁻¹ (Karray k x) (Garray g k n x) +
    2 * pairH (g x)⁻¹ (Farray k n x) (Harray g x))

def remainderRate (g k : ℝ → X → Mat) (n : ℝ → X → ℝ) (m : X → ℝ) (t : ℝ) (x : X) :=
  lowRate g k m t x + coeffRate (g t) (k t) (n t) m x + forcingRate (g t) (k t) (n t) m x +
    waveError (g t) (k t) (n t) m x - gaugeError (g t) (k t) (n t) m x -
    momentumPair (g t) (k t) (n t) m x

private theorem scaled_square {f : ℝ → ℝ} {a t : ℝ} (c d : ℝ)
    (hf : HasDerivWithinAt f a (Ici 0) t) :
    HasDerivWithinAt (fun s => (c*(d*f s))^2) (2 * (c*(d*f t)) * (c*(d*a))) (Ici 0) t := by
  have he := ((hf.const_mul d).const_mul c).pow 2
  norm_num at he
  exact he

private theorem square_rate {f : ℝ → ℝ} {a t : ℝ} (c : ℝ)
    (hf : HasDerivWithinAt f a (Ici 0) t) :
    HasDerivWithinAt (fun s => (c*f s)^2) (2 * (c*f t) * (c*a)) (Ici 0) t := by
  simpa only [one_mul] using scaled_square c 1 hf

variable {R Λ M b t A : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {m : X → ℝ} {x : X}

namespace Evolution
variable (h : Evolution R Λ M b g k n)
include h

variable (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)
include ht hx

theorem lower_rate (m : X → ℝ) :
    HasDerivWithinAt (fun s => ζ m x ^ 2 * Usq (g s) (k s) x)
      (lowRate g k m t x) (Ici 0) t := by
  let f (s : ℝ) :=
    (∑ i, ∑ j, (ζ m x * ((weight x)⁻¹ * (g s x i j - I i j))) ^ 2) +
    (∑ p, ∑ i, ∑ j, (ζ m x * K (g s) p i j x)^2) +
    ∑ i, ∑ j, (ζ m x * k s x i j)^2
  have hh : HasDerivWithinAt f (lowRate g k m t x) (Ici 0) t := by
    unfold f lowRate
    refine HasDerivWithinAt.add (HasDerivWithinAt.add ?_ ?_) ?_
    · exact HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
        scaled_square _ _ (((h.g_smooth.coord i j).has_time ht hx).sub_const _)
    · exact HasDerivWithinAt.fun_sum fun p _ => HasDerivWithinAt.fun_sum fun i _ =>
        HasDerivWithinAt.fun_sum fun j _ => square_rate _ ((h.g_smooth.K p i j).has_time ht hx)
    · exact HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
        square_rate _ ((h.k_smooth.coord i j).has_time ht hx)
  refine hh.congr_of_eventuallyEq_of_mem ?_ ht.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with s hs h'
  rw [Usq,D_K (h.slice s ⟨hs,h'⟩).g_smooth hx,EuclideanSpace.real_norm_sq_eq]
  simp only [f,frobenius_norm_sq,Karray,WithLp.ofLp_toLp,Fintype.sum_prod_type,Matrix.sub_apply,
    mul_pow,mul_add,Finset.mul_sum]

theorem density_rate (hm : Multiplier R M m) :
    densityRate g k m t x =
      waveFlux (g t) (k t) (n t) m x + gaugeFlux (g t) (k t) (n t) m x +
        remainderRate g k n m t x := by
  have hd := (((h.highK_rate ht hx).add (h.highH_rate ht hx)).const_mul (m x ^ 2)).add
    (h.lower_rate ht hx m)
  have he := hd.derivWithin (uniqueDiffOn_Ici _ _ ht.1)
  unfold densityRate density
  erw [he]
  have hs := (h.slice t ht).principal_terms hx m
  rw [(h.slice t ht).wave_decomp hm hx,(h.slice t ht).gauge_decomp hm hx] at hs
  unfold remainderRate coeffRate forcingRate
  linarith only [hs]

end Evolution
end Curvature.Restart.Exterior
