import Curvature.Restart.NormalBounds.Dilation.Frames
import Curvature.Restart.WeightedExterior.Pointwise

/-!
# The matrix representation of the first gradient

The full Frobenius norm is precisely the Euclidean coordinate norm
on the ordered pairs of spatial indices. This comparison applies
to the zeroth order and each gradient row separately.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.NormalBounds

open Harmonic (metricMatrix)
open ClassicalLapse (Ω EndData InitialCharts arrayConstant chartArray)
open Extension.Classical (Wnorm MemW classicalPartial MatArray entries)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Dilation
open Extension.Ball.Density (D₁ eLpNorm_gradient_le_sum)
open Exterior (Mat)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Region}
    {f : X → E} {F : X → MatArray}

theorem zero_le_W (V : Region) (f : X → E) (q : ℕ) :
    lp V f 2 ≤ Wnorm V q 2 f := by
  have hh := Finset.single_le_sum (f := fun a : JetIndex q =>
    eLpNorm (Weighted.derivative V a.val f) 2 (vol V)) (fun _ _ => zero_le)
      (Finset.mem_univ (Weighted.zeroIndex q))
  simpa only [Weighted.zeroIndex_val,Weighted.derivative_zero] using! hh

theorem gradient_le_W [FiniteDimensional ℝ E] (hf : ContDiffOn ℝ ∞ f V) :
    lp V (classicalGradient f) 2 ≤ Wnorm V 1 2 f := by
  let a (i : Fin 3) : JetIndex 1 := ⟨Mixed.unitIndex i,Weighted.mem_indices.mpr (by simp)⟩
  have hi : Function.Injective a := by
    intro i j h
    by_contra hn
    have hh := congrFun (congrArg Subtype.val h) i
    simp [a,Mixed.unitIndex,Pi.single_eq_of_ne hn] at hh
  have hc := (Weighted.ExteriorCutoff.D₁_smooth hf).continuousOn
  have hm (i : Fin 3) : AEStronglyMeasurable (fun x => classicalGradient f x i) (vol V) :=
    ((PiLp.continuous_apply 2 _ i).comp_continuousOn hc).aestronglyMeasurable
      V.isOpen.measurableSet
  let g (α : JetIndex 1) := eLpNorm (Weighted.derivative V α.val f) 2 (vol V)
  refine (eLpNorm_gradient_le_sum (G := classicalGradient f) (by norm_num : (1:ℝ≥0∞) ≤ 2) hm).trans ?_
  have he (i : Fin 3) :
      eLpNorm (fun x => classicalGradient f x i) 2 (vol V) = g (a i) := by
    unfold g
    rw [eLpNorm_congr_ae (WaveAtlas.Spatial.derivative_formula hf _)]
    simp only [a,Weighted.coordinateDirections_unit]
    rfl
  simp_rw [he]
  rw [← Finset.sum_image hi.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)

def entriesIso : MatArray ≃ₗᵢ[ℝ] Mat :=
  { entries with
    norm_map' := by
      intro A
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [frobenius_norm_sq,Extension.Classical.matrix_length_sq] }

theorem matrix_gradient {x : X} (hf : DifferentiableAt ℝ F x) :
    ‖D 1 (entries ∘ F) x‖ = ‖classicalGradient F x‖ := by
  rw [Exterior.D_one]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L := entriesIso.toContinuousLinearEquiv.toContinuousLinearMap
  change ‖fderiv ℝ (L ∘ F) x (Sobolev.axis i)‖ ^ 2 = _
  rw [fderiv_comp _ L.differentiableAt hf,L.fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg (· ^ 2) (entriesIso.norm_map _)

end Dilation

namespace ChartBound
open Dilation
variable {d : MaximalData} {H : EndData d}
    {g k : BilinearField I d.M} {n : d.M → ℝ} {U : ℕ → ℝ}
    (C : InitialCharts H) (h : ChartBound C.A g k n U)
include h

theorem dk_dilate :
    lp (exterior (2*H.R)) (D 1 (metricMatrix H.Φ k)) 2 ≤ ENNReal.ofReal (U 1) := by
  have hs := (scaled_form C k).smooth H.pos (h.smooth 0).2.1
  refine le_trans (le_of_eq ?_) ((gradient_le_W hs).trans
    (le_add_self.trans (h.mem_dilate C 1).2.2))
  rw [← show entries ∘ chartArray H.Φ k = metricMatrix H.Φ k from
    funext fun _ => entries.apply_symm_apply _]
  unfold lp
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [ae_restrict_mem (exterior (2*H.R)).isOpen.measurableSet] with x hx
  exact matrix_gradient ((hs.contDiffAt ((exterior _).isOpen.mem_nhds hx)).differentiableAt
    (by simp))

theorem length_eq {x : X} (hx : x ∈ exterior (2*H.R)) :
    (Exterior.u (metricMatrix H.Φ g) (metricMatrix H.Φ k) +
      Exterior.v (n ∘ H.Φ.symm)) x =
    ‖classicalGradient (chartArray H.Φ g) x‖ + ‖chartArray H.Φ k x‖ +
      ‖classicalGradient (n ∘ H.Φ.symm) x‖ := by
  have hs := (scaled_form C g).smooth H.pos (h.smooth 0).1
  have he := matrix_gradient ((hs.contDiffAt ((exterior _).isOpen.mem_nhds hx)).differentiableAt
    (by simp))
  rw [Pi.add_apply,Exterior.u,Exterior.v,Exterior.D_one (n ∘ H.Φ.symm)]
  have hr : entries ∘ chartArray H.Φ g = metricMatrix H.Φ g :=
    funext fun _ => entries.apply_symm_apply _
  rw [hr] at he
  rw [he]
  have he' : ‖metricMatrix H.Φ k x‖ = ‖chartArray H.Φ k x‖ := by
    exact (entriesIso.symm.norm_map _).symm
  rw [he']
  rfl

end ChartBound
end Curvature.Restart.NormalBounds
