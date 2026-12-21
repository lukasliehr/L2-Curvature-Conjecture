import Curvature.Einstein.NormalFlow.Field
import Curvature.Einstein.Filled.Ordered.Directions
import Curvature.Einstein.Harmonic

/-!
# A single filled wave patch

Definition `st:fd203-3:patch`. The open constraints and the wave
gauge are imposed only in the vacuum region. The metric comparison
and first derivative bound use the whole slab. All hypersurface data
are measured in the prescribed coordinates at time zero.
-/

open Filter MeasureTheory Metric Module Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas

open Einstein (point spacePart Sym metric scalarWave coordinate canonicalSet)
open Einstein.Iteration (openSlab)
open Einstein.CanonicalData (Field g₀ g₁ secondForm pairing)

open Sobolev (axis)

structure Patch (Λ T J : ℝ) (Ω : Set Weighted.X)
    (h k : Field) (G : Einstein.X → Sym 4) : Prop where
  lambda : 1 ≤ Λ
  time : T ∈ Ioc (0:ℝ) 1
  bound : 1 ≤ J
  smooth : ContDiffOn ℝ ∞ G (openSlab (2*T))
  region : MapsTo G (openSlab (2*T)) (canonicalSet (2*Λ))
  data : Einstein.HasData (openSlab (2*T)) G (g₀ h) (g₁ h k)
  induced : ∀ x v w, pairing (G (point 0 x)) (point 0 v) (point 0 w) =
    v.ofLp ⬝ᵥ h x *ᵥ w.ofLp
  second : secondForm (openSlab (2*T)) G = k
  vacuum : ∀ z ∈ Einstein.NormalFlow.slab (2*T) Ω, Chart.ricci (metric G) z = 0
  wave : ∀ z ∈ Einstein.NormalFlow.slab (2*T) Ω, ∀ i, scalarWave G (coordinate i) z = 0
  first : ∀ z ∈ openSlab (2*T),
    ‖Einstein.Filled.Ordered.array 1 G (z 0) (spacePart z)‖ ≤ J

namespace Patch

variable {Λ T J : ℝ} {Ω : Set Weighted.X} {h k : Field} {G : Einstein.X → Sym 4}
    (P : Patch Λ T J Ω h k G)

include P in
theorem flow_setting : Einstein.NormalFlow.Setting (2*Λ) T univ G := by
  have hs : Einstein.NormalFlow.slab T univ ⊆ openSlab (2*T) := by
    rw [Einstein.NormalFlow.slab_univ]
    intro z hz
    exact Ioo_subset_Ioo (by linarith [P.time.1] : -(2*T) ≤ -T) (by linarith [P.time.1]) hz
  exact ⟨by linarith [P.lambda],P.time.1,isOpen_univ,P.smooth.mono hs,P.region.mono_left hs⟩

theorem first_square (G : Einstein.X → Sym 4) (z : Einstein.X) :
    ‖Einstein.Filled.Ordered.array 1 G (z 0) (spacePart z)‖ ^ 2 =
      ∑ i : Fin 4, Einstein.entryNorm (Einstein.jet G z i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  let e : (Fin 1 → Fin 4) ≃ Fin 4 := Equiv.funUnique _ _
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [Einstein.Filled.Ordered.array,WithLp.ofLp_toLp,Einstein.norm_entryEquiv,
    Einstein.point_spacePart,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil]
  rfl

include P in
theorem first_operator (z : Einstein.X) (hz : z ∈ openSlab (2*T)) :
    ‖fderiv ℝ G z‖ ≤ J := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans P.bound)
  intro v
  let d (i : Fin 4) := Einstein.entryNorm (Einstein.jet G z i)
  have he : fderiv ℝ G z v = ∑ i : Fin 4, v i • Einstein.jet G z i := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul ..
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => d i * |v i|)
    fun i _ => ?_).trans ?_)
  · rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (Einstein.op_le_entryNorm _) (abs_nonneg _)
  · apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans P.bound) (norm_nonneg _))
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun i => |v i|)).trans ?_
    have hh := pow_le_pow_left₀ (norm_nonneg _) (P.first z hz) 2
    rw [first_square] at hh
    simp only [sq_abs,mul_pow,EuclideanSpace.real_norm_sq_eq]
    exact mul_le_mul_of_nonneg_right hh (by positivity)

end Patch
end Curvature.WaveAtlas
