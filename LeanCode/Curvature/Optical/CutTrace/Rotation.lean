import Curvature.Optical.CutTrace.Transport
import Curvature.Optical.CutTrace.Integral

/-!
# Uniform weak half-order control of the rotation form

The time derivative of the corrected form is a finite sum of
coefficient multiples of half-order products. The scalar majorant
has integral quadratic in the energies. Apply the interval increment
identity before putting the two torsion endpoint terms back.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.ProductEnvelope (cost cost_pos)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η t B : ℝ} {H : Hodge.Setting s E M} {P : Planar.Geometry K s}

theorem size_entry_le_listSize {ι : Type*} [Fintype ι] (a : ℝ) (f : ι → X → ℝ) (i : ι) :
    size a (f i) ≤ listSize a f := by
  have he : (size a (f i) ^ 2) ^ (1/2:ℝ) = size a (f i) := by
    rw [← ENNReal.rpow_natCast_mul]
    norm_num
  exact he.symm.trans_le (ENNReal.rpow_le_rpow
    (Finset.single_le_sum (f := fun i => size a (f i) ^ 2) (fun _ _ => bot_le)
      (Finset.mem_univ i)) (by norm_num))

def coframeCost (K : ℝ) := multiplierCost (K + 4*K^3)
def lapseCost (K B : ℝ) := multiplierCost (K + K^2*(4*B))
def rateCost (K B : ℝ) := 12 * lapseCost K B * coframeCost K * cost * B^2
def rotationCost (K B : ℝ) := rateCost K B + K + 4 * coframeCost K * B

namespace Assumptions

variable (h : Assumptions H P η) (hB : 0 ≤ B) (hc : Controls H (B*η))
include h

theorem initial_rotation (i : Pair) : Weak (1/2) (fun x => rotation H i (0,x)) (K*η) := by
  have h₀ : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr H.time.1.le
  refine Weak.of_size (mul_nonneg h.pos.le h.eta.1)
    (smooth_slice (rotation_smooth H i) h₀).continuous ?_
  refine (size_entry_le_listSize (1/2) (fun i y => rotation H i (0,y)) i).trans ?_
  have hm := h.main
  exact le_trans (le_trans (le_add_self) (le_self_add)) hm

include hc

theorem correction_bound (ht : t ∈ Icc 0 s) (i : Pair) :
    Weak (1/2) (fun x => correction H i (t,x)) (2 * coframeCost K * (B*η)) := by
  have hz (j) := Weak.of_positive
    (slice_continuous (h.first_smooth H.zeta_smooth j).continuousOn ht)
    ((hc.zeta j).half t ht)
  have he := ((hz 1).coeff (h.dual_coeff ht i 0) (.inl rfl)).sub
    ((hz 0).coeff (h.dual_coeff ht i 1) (.inl rfl))
  rw [two_mul,add_mul]
  exact he

include hB

theorem rate_bound (i : Pair) :
    Integrated s (rate H i) (rateCost K B * η^2) := by
  let T := cost * (B*η) * (B*η)
  have hk := h.pos
  have hd : B * η ≤ B := mul_le_of_le_one_right hB h.eta.2
  have hz (a b c) : Integrated s
      (fun z => second H H.χ a b z * first H H.zeta c z) T :=
    Integrated.product (hc.chi a b) (hc.zeta c) H.time.1
      (h.second_smooth (chi_smooth H) a b).continuousOn (h.first_smooth H.zeta_smooth c).continuousOn
  have hκ (a b) : Integrated s
      (fun z => second H H.χ a a z * first H H.kappaBar b z) T :=
    Integrated.product (hc.chi a a) (hc.kappaBar b) H.time.1
      (h.second_smooth (chi_smooth H) a a).continuousOn (h.first_smooth H.kappaBar_smooth b).continuousOn
  have hu (j) : Integrated s (source H j) (2 * (T+T)) :=
    Integrated.sum₂ (fun k => (hz j k k).add (hκ k j))
  have hv (j) : Integrated s (drift H j) (T+T) := (hz j 0 1).sub (hz j 1 0)
  have hw := ((hu 1).sub (hv 0)).coeff (g := coefficient H i 0) (by positivity)
    (fun _ ht => h.dual_coeff ht i 0)
  have hw' := ((hu 0).add (hv 1)).coeff (g := coefficient H i 1) (by positivity)
    (fun _ ht => h.dual_coeff ht i 1)
  have hrate := (hw.sub hw').coeff (g := H.n) (by positivity) (fun _ ht => h.lapse_coeff hc hd ht)
  convert hrate using 1
  · rfl
  unfold rateCost coframeCost lapseCost T
  ring

theorem rotation_bound (ht : t ∈ Icc 0 s) (i : Pair) :
    Weak (1/2) (fun x => rotation H i (t,x)) (rotationCost K B * η) := by
  have h₀ : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr H.time.1.le
  have hd := (h.rate_bound hB hc i).increment (h.remainder_smooth i).continuousOn
    (h.rate_smooth i).continuousOn (fun _ ht x => h.transport ht x i) ht
  have hr := (hd.add ((h.initial_rotation i).sub (h.correction_bound hc h₀ i))).add
    (h.correction_bound hc ht i)
  have he : (fun x => remainder H i (t,x) - remainder H i (0,x) +
      (rotation H i (0,x) - correction H i (0,x)) + correction H i (t,x)) =
    fun x => rotation H i (t,x) := by funext x; unfold remainder; ring
  rw [he] at hr
  apply hr.mono
  have hk := h.pos
  have h₁ : 0 ≤ rateCost K B := by
    have hu := multiplierCost_nonneg (show 0 ≤ K + 4*K^3 by positivity)
    have hv := multiplierCost_nonneg (show 0 ≤ K + K^2*(4*B) by positivity)
    have := cost_pos
    unfold rateCost lapseCost coframeCost
    positivity
  have h₂ : η^2 ≤ η := by nlinarith only [h.eta.1,h.eta.2]
  unfold rotationCost
  linarith only [mul_le_mul_of_nonneg_left h₂ h₁]

end Assumptions
end Curvature.Optical.CutTrace
