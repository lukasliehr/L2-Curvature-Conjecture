import Curvature.Restart.WeightedData.Algebra

/-!
# Compact divergence terms of the top-order energy

The two wave terms combine into one derivative of a product.
The gauge terms differentiate the metric coefficient and K.
All divergence terms have zero integral on the open exterior.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Transport (smooth_H smooth_K smooth_part Diff)
open Sobolev (local_integration_by_parts CompactIn)

def A (g : X → Mat) (m n : X → ℝ) (i j l d r t : Idx) (x : X) :=
  coeff g m i j l d x * n x * (g x)⁻¹ r t

def waveFlux (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ d, ∑ r, ∑ t, -2 * part r
    (fun y => A g m n i j l d r t y * (K k p i j y * H g p t l d y)) x

def waveError (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ d, ∑ r, ∑ t, 2 * part r (A g m n i j l d r t) x *
    K k p i j x * H g p t l d x

def gaugeFlux (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ d, 4 * part i
    (fun y => coeff g m i j l d y * (K k p l d y * V g n p j y)) x

def gaugeError (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  ∑ p, ∑ i, ∑ j, ∑ l, ∑ d, 4 * part i (coeff g m i j l d) x * K k p l d x * V g n p j x

def momentumPair (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  ∑ p, ∑ j, ∑ d, 4 * m x ^ 2 * (g x)⁻¹ j d * 𝒟 g k p d x * V g n p j x

theorem momentumPair_eq (g k : X → Mat) (n m : X → ℝ) (x : X) :
    momentumPair g k n m x = ∑ p, ∑ i, ∑ j, ∑ l, ∑ d,
      4 * coeff g m i j l d x * part i (K k p l d) x * V g n p j x := by
  simp only [momentumPair,𝒟,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_lhs =>
    enter [2,j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun d _ => ?_
  unfold coeff
  ring

def ZeroIntegral (R : ℝ) (f : X → ℝ) : Prop :=
  Integrable f (vol (exterior R)) ∧ ∫ x, f x ∂vol (exterior R) = 0

namespace ZeroIntegral
variable {R : ℝ} {f g : X → ℝ}

theorem sum {ι : Type*} [Fintype ι] {F : ι → X → ℝ} (h : ∀ i, ZeroIntegral R (F i)) :
    ZeroIntegral R (fun x => ∑ i, F i x) := by
  have hh (i : ι) (_ : i ∈ Finset.univ) := (h i).1
  refine ⟨integrable_finsetSum _ hh,?_⟩
  rw [integral_finsetSum _ hh]
  exact Finset.sum_eq_zero fun i _ => (h i).2

theorem scale (c : ℝ) (h : ZeroIntegral R f) : ZeroIntegral R (fun x => c * f x) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2,mul_zero]⟩

theorem add (h : ZeroIntegral R f) (j : ZeroIntegral R g) :
    ZeroIntegral R (fun x => f x + g x) :=
  ⟨h.1.add j.1,by rw [integral_add h.1 j.1,h.2,j.2,add_zero]⟩

theorem derivative (hf : ContDiffOn ℝ ∞ f (exterior R))
    (hk : CompactIn (exterior R) f) (i : Idx) : ZeroIntegral R (part i f) := by
  obtain ⟨_,hi,he⟩ := local_integration_by_parts (μ := volume) (RicciCoordinates.axis i)
    (exterior R).isOpen (hf.of_le (by simp)) (contDiffOn_const (c := (1:ℝ))) (.inl hk)
  simp only [mul_one] at hi
  exact ⟨hi,by simpa [part,vol] using he⟩

end ZeroIntegral

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h

variable (hm : Multiplier R M m)
include hm

theorem smooth_A (i j l d r t : Idx) :
    ContDiffOn ℝ ∞ (Exterior.A g m n i j l d r t) (exterior R) :=
  ((h.coeff_smooth hm i j l d).mul h.n_smooth).mul (h.smooth_a r t)

theorem wave_decomp (hx : x ∈ exterior R) :
    waveMain g k n m x = waveFlux g k n m x + waveError g k n m x := by
  simp only [waveMain,waveFlux,waveError,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun t _ => ?_
  have hd := (Diff.of_smooth (h.smooth_A hm i j l d r t) hx r).mul
    ((Diff.of_smooth (smooth_K h.k_smooth p i j) hx r).mul
      (Diff.of_smooth (smooth_H h.g_smooth p t l d) hx r))
  rw [hd.2]
  unfold Exterior.A
  ring

theorem gauge_decomp (hx : x ∈ exterior R) :
    gaugeMain g k n m x = gaugeFlux g k n m x - gaugeError g k n m x - momentumPair g k n m x := by
  rw [momentumPair_eq]
  simp only [gaugeMain,gaugeError,gaugeFlux,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun d _ => ?_
  have hd := (Diff.of_smooth (h.coeff_smooth hm i j l d) hx i).mul
    ((Diff.of_smooth (smooth_K h.k_smooth p l d) hx i).mul
      (Diff.of_smooth (h.smooth_V p j) hx i))
  rw [hd.2]
  ring

theorem wave_zero : ZeroIntegral R (waveFlux g k n m) := by
  unfold waveFlux
  refine ZeroIntegral.sum fun p => ZeroIntegral.sum fun i => ZeroIntegral.sum fun j =>
    ZeroIntegral.sum fun l => ZeroIntegral.sum fun d => ZeroIntegral.sum fun r =>
    ZeroIntegral.sum fun t => ZeroIntegral.scale (-2) (ZeroIntegral.derivative ?_ ?_ r)
  · exact (h.smooth_A hm i j l d r t).mul ((smooth_K h.k_smooth p i j).mul
      (smooth_H h.g_smooth p t l d))
  · refine ⟨tsupport m,hm.compact,hm.support,fun _ _ hz => ?_⟩
    simp [Exterior.A,coeff,image_eq_zero_of_notMem_tsupport hz]

theorem gauge_zero : ZeroIntegral R (gaugeFlux g k n m) := by
  unfold gaugeFlux
  refine ZeroIntegral.sum fun p => ZeroIntegral.sum fun i => ZeroIntegral.sum fun j =>
    ZeroIntegral.sum fun l => ZeroIntegral.sum fun d =>
    ZeroIntegral.scale 4 (ZeroIntegral.derivative ?_ ?_ i)
  · exact (h.coeff_smooth hm i j l d).mul ((smooth_K h.k_smooth p l d).mul (h.smooth_V p j))
  · refine ⟨tsupport m,hm.compact,hm.support,fun _ _ hz => ?_⟩
    simp [coeff,image_eq_zero_of_notMem_tsupport hz]

end Slice
end Curvature.Restart.Exterior
