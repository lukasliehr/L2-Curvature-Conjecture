import Curvature.Wave.LeviCivita.Divergence
import Curvature.Wave.Normal.Equivalence

/-!
# The wave operator as a trace of the covariant Hessian

The first part of the proof for Definition `st:fm161-2:impulse-data`. On an open set with a smooth
Lorentz metric the operator `ρ⁻¹∂_μ(ρg^{μν}∂_νv)` on distributions equals the metric trace
`g^{μν}(∂_μ∂_νv - Γ^α_{μν}∂_αv)`. The classical identity for the coordinate functions gives the
contraction of the Christoffel symbols and the weak product rule gives the rest.
-/

open Matrix MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Wave.Normal.MetricOn

open CoordinateMetric (Mat ρ)
open LineDeriv (lineDerivOp_sum)
open Restart.Completed (mulDist mulDist_apply leibniz smooth_partial)

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Opens (Point d)}
  {G : Point d → Mat (d+1)} (h : MetricOn G O) (hd : 0 < d)
include h

/-- The metric on an open set as a coordinate metric. -/
def coordinate : CoordinateMetric d where
  domain := ⟨hd,O,none,O.isOpen⟩
  g := G
  smooth := CoordinateDomain.smooth_iff_joint.mpr h.smooth
  lorentz := h.lorentz

theorem coordinate_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hf : ContDiffOn ℝ ∞ f O) {p : Point d} (hp : p ∈ O) (i : Fin (d+1)) :
    (h.coordinate hd).domain.derivative i f p = fderiv ℝ f p (direction i) := by
  have hs : (h.coordinate hd).domain.HasOrder (0+1) f :=
    CoordinateDomain.hasOrder_of_joint (contDiffOn_infty.mp hf _)
  rw [hs.eq_fderiv hp]
  change fderivWithin ℝ f O p _ = _
  rw [fderivWithin_of_isOpen O.isOpen hp]
  congr 1

/-- The coefficients `g^{μν}`. -/
theorem smooth_inverse (i j : Fin (d+1)) : ContDiffOn ℝ ∞ (fun p => (G p)⁻¹ i j) O :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((Einstein.matrix_inverse_smooth (Fin (d+1))).2.1.comp h.smooth
      fun p hp => (h.lorentz p hp).det_neg.ne)

/-- The Christoffel symbols `Γ^k_{ij}` of the metric. -/
def symbol (i k j : Fin (d+1)) (p : Point d) : ℝ := (h.coordinate hd).Γ p i k j

theorem smooth_symbol (i k j : Fin (d+1)) : ContDiffOn ℝ ∞ (h.symbol hd i k j) O := by
  have hD : ∀ a b c, ContDiffOn ℝ ∞ (fun p => (h.coordinate hd).domain.derivative a G p b c) O := by
    intro a b c
    refine ContDiffOn.congr ((Matrix.entryLinearMap ℝ ℝ b c).toContinuousLinearMap.contDiff
      |>.comp_contDiffOn ((h.smooth.fderiv_of_isOpen O.isOpen (by simp)).clm_apply
        (contDiffOn_const (c := direction a)))) fun p hp => ?_
    rw [h.coordinate_derivative hd h.smooth hp]
    rfl
  refine ContDiffOn.congr (contDiffOn_const (c := (1/2:ℝ)) |>.mul (ContDiffOn.sum (s := Finset.univ)
    fun l _ => (h.smooth_inverse k l).mul (((hD i j l).add (hD j i l)).sub (hD l i j))))
      fun p _ => (h.coordinate hd).christoffel p i k j

/-- The contraction `ρ⁻¹∂_i(ρg^{ik}) = -g^{ij}Γ^k_{ij}`. -/
theorem contraction {p : Point d} (hp : p ∈ O) (k : Fin (d+1)) :
    (ρ (G p))⁻¹ * ∑ i, fderiv ℝ (fun q => ρ (G q) * (G q)⁻¹ i k) p (direction i) =
      -∑ i, ∑ j, (G p)⁻¹ i j * h.symbol hd i k j p := by
  let M := h.coordinate hd
  let π : Point d →L[ℝ] ℝ := Fin.cases (ContinuousLinearMap.fst ℝ ℝ (Eucl d))
    (fun j => (EuclideanSpace.proj j : Eucl d →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)) k
  have hπ : ∀ i, π (direction i) = if i = k then 1 else 0 := by
    intro i
    cases k using Fin.cases <;> cases i using Fin.cases <;>
      simp [π,direction,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),eq_comm]
  have hs : ContDiffOn ℝ ∞ (π : Point d → ℝ) O := π.contDiff.contDiffOn
  have hπd : ∀ j, ∀ q ∈ O, M.domain.derivative j π q = if j = k then 1 else 0 := by
    intro j q hq
    rw [h.coordinate_derivative hd hs hq,π.fderiv,hπ]
  have hs₂ : M.domain.HasOrder 2 π :=
    CoordinateDomain.hasOrder_of_joint (contDiffOn_infty.mp hs 2)
  have hdd : ∀ i j, M.domain.derivative i (M.domain.derivative j π) p = 0 := by
    intro i j
    have hc : ContDiffOn ℝ ∞ (M.domain.derivative j π) O :=
      contDiffOn_const (c := if j = k then (1:ℝ) else 0) |>.congr (hπd j)
    rw [h.coordinate_derivative hd hc hp,
      Filter.EventuallyEq.fderiv_eq (f := fun _ => if j = k then (1:ℝ) else 0)
        (Filter.eventuallyEq_of_mem (O.isOpen.mem_nhds hp) (hπd j)),
      fderiv_const_apply]
    rfl
  have ht := M.hessian_trace hp hs₂
  rw [M.scalarBox_apply] at ht
  have h₁ : ∀ i j, M.hessian π p i j = -h.symbol hd i k j p := by
    intro i j
    rw [M.hessian_apply hs₂ hp,hdd,zero_sub,Finset.sum_eq_single k]
    · rw [hπd k p hp,if_pos rfl,mul_one]
      rfl
    · intro l _ hl
      rw [hπd l p hp,if_neg hl,mul_zero]
    · exact fun hk => absurd (Finset.mem_univ k) hk
  have h₂ : ∀ i, M.domain.derivative i (fun q => ∑ j, (ρ (M.g q) * (M.g q)⁻¹ i j) *
      M.domain.derivative j π q) p = fderiv ℝ (fun q => ρ (G q) * (G q)⁻¹ i k) p (direction i) := by
    intro i
    have he : EqOn (fun q => ∑ j, (ρ (M.g q) * (M.g q)⁻¹ i j) * M.domain.derivative j π q)
        (fun q => ρ (G q) * (G q)⁻¹ i k) O := by
      intro q hq
      change ∑ j, _ = _
      rw [Finset.sum_eq_single k]
      · rw [hπd k q hq,if_pos rfl,mul_one]
        rfl
      · intro l _ hl
        rw [hπd l q hq,if_neg hl,mul_zero]
      · exact fun hk => absurd (Finset.mem_univ k) hk
    rw [h.coordinate_derivative hd ((h.smooth_coefficient i k).congr he) hp,
      Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (O.isOpen.mem_nhds hp) he)]
  simp only [h₁,h₂,mul_neg,Finset.sum_neg_distrib] at ht
  exact ht.symm

/-- The two forms of the wave operator on distributions. -/
theorem box_trace (v : 𝓓'(O, F)) : h.box v = ∑ i, ∑ j, mulDist (h.smooth_inverse i j)
    ((∂_{direction i} (∂_{direction j} v : 𝓓'(O, F)) : 𝓓'(O, F)) -
      ∑ k, mulDist (h.smooth_symbol hd i k j) (∂_{direction k} v : 𝓓'(O, F))) := by
  have hr := h.smooth_inv_density
  have h₁ : h.box v = (∑ i, ∑ j, mulDist (h.smooth_inverse i j)
      (∂_{direction i} (∂_{direction j} v : 𝓓'(O, F)) : 𝓓'(O, F))) + ∑ i, ∑ j,
        mulDist (hr.mul (smooth_partial (h.smooth_coefficient i j) (direction i)))
          (∂_{direction j} v : 𝓓'(O, F)) := by
    rw [box,divergence,map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lineDerivOp_sum,map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [leibniz,map_add,mulDist_mul,mulDist_mul,add_comm]
    congr 1
    refine mulDist_congr _ _ (fun p hp => ?_) _
    change (ρ (G p))⁻¹ * (ρ (G p) * (G p)⁻¹ i j) = _
    rw [← mul_assoc,inv_mul_cancel₀ (h.density_pos hp).ne',one_mul]
  have hc : ∀ k, ContDiffOn ℝ ∞ (fun p => ∑ i, (ρ (G p))⁻¹ *
      fderiv ℝ (fun q => ρ (G q) * (G q)⁻¹ i k) p (direction i)) O := fun k =>
    ContDiffOn.sum fun i _ => hr.mul (smooth_partial (h.smooth_coefficient i k) (direction i))
  have hz : ∀ i k, ContDiffOn ℝ ∞ (fun p => ∑ j, (G p)⁻¹ i j * h.symbol hd i k j p) O :=
    fun i k => ContDiffOn.sum fun j _ => (h.smooth_inverse i j).mul (h.smooth_symbol hd i k j)
  have hz' : ∀ k, ContDiffOn ℝ ∞ (fun p => ∑ i, ∑ j, (G p)⁻¹ i j * h.symbol hd i k j p) O :=
    fun k => ContDiffOn.sum fun i _ => hz i k
  have h₂ : (∑ i, ∑ j, mulDist (hr.mul (smooth_partial (h.smooth_coefficient i j) (direction i)))
      (∂_{direction j} v : 𝓓'(O, F))) = -∑ i, ∑ j, ∑ k, mulDist (h.smooth_inverse i j)
        (mulDist (h.smooth_symbol hd i k j) (∂_{direction k} v : 𝓓'(O, F))) := by
    rw [Finset.sum_comm]
    have hk : ∀ k, ∑ i, mulDist (hr.mul (smooth_partial (h.smooth_coefficient i k) (direction i)))
        (∂_{direction k} v : 𝓓'(O, F)) = -∑ i, ∑ j, mulDist (h.smooth_inverse i j)
          (mulDist (h.smooth_symbol hd i k j) (∂_{direction k} v : 𝓓'(O, F))) := by
      intro k
      rw [← mulDist_sum Finset.univ (hc k) (fun i => hr.mul
        (smooth_partial (h.smooth_coefficient i k) (direction i))) (fun _ _ => rfl),
        mulDist_neg (hc k) (hz' k) (fun p hp => by
          rw [← Finset.mul_sum]
          exact h.contraction hd hp k),
        mulDist_sum Finset.univ (hz' k) (fun i => hz i k) (fun _ _ => rfl)]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      rw [mulDist_sum Finset.univ (hz i k) (fun j => (h.smooth_inverse i j).mul
        (h.smooth_symbol hd i k j)) (fun _ _ => rfl)]
      exact Finset.sum_congr rfl fun j _ => (mulDist_mul _ _ _).symm
    rw [Finset.sum_congr rfl fun k _ => hk k,Finset.sum_neg_distrib]
    refine congrArg Neg.neg ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h₁,h₂,← sub_eq_add_neg]
  simp only [map_sub,map_sum,Finset.sum_sub_distrib]

end Curvature.Wave.Normal.MetricOn
