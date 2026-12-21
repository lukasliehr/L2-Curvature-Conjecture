import Curvature.Analysis.CalderonZygmund.Newton.Fundamental

/-!
# Smooth Newton potentials with compact input

For Proposition 11.17 (`sc:cz:newton`), part (c), the identities hold
pointwise. All directional derivatives retain the same integral
representative. Reflection of the test contributes one minus sign
per derivative in the convolution variable.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

open Sobolev (directional coordinateDirections MultiIndex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E}

def potential (f : X → E) := convolve N f

variable (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
include hf hk

omit [CompleteSpace E] in
theorem potential_integrable (x : X) : Integrable (fun y => N (x-y) • f y) :=
  (integrable_swap N f x).mp
    ((Sobolev.test_convolution (ContinuousLinearMap.lsmul ℝ (E := E) ℝ) N_local hf hk).1 x)

omit [CompleteSpace E] in
theorem potential_smooth : ContDiff ℝ ∞ (potential f) :=
  (Sobolev.test_convolution (ContinuousLinearMap.lsmul ℝ (E := E) ℝ) N_local hf hk).2.1

omit [CompleteSpace E] in
theorem potential_directional (vs : List X) (x : X) :
    Integrable (fun y => N y • directional vs f (x-y)) ∧
    directional vs (potential f) x = potential (directional vs f) x :=
  (Sobolev.test_convolution (ContinuousLinearMap.lsmul ℝ (E := E) ℝ) N_local hf hk).2.2 vs x

omit [CompleteSpace E] in
theorem potential_partial (a : MultiIndex 3) (x : X) :
    Integrable (fun y => N (x-y) • directional (coordinateDirections a) f y) ∧
    directional (coordinateDirections a) (potential f) x =
      ∫ y, N (x-y) • directional (coordinateDirections a) f y := by
  obtain ⟨hi,he⟩ := potential_directional hf hk (coordinateDirections a) x
  exact ⟨(integrable_swap _ _ _).mp hi,he.trans (convolve_swap _ _ _)⟩

omit hk [CompleteSpace E] in
theorem reflected_D (x : X) (i : Fin 3) :
    D i (fun y => f (x-y)) = fun y => -D i f (x-y) := by
  funext y
  have hd := ((hf.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x))
  refine (DFunLike.congr_fun hd.fderiv (axis i)).trans ?_
  simp [D]

omit hk [CompleteSpace E] in
theorem reflected_laplacian (x y : X) :
    laplacian (fun u => f (x-u)) y = laplacian f (x-y) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reflected_D hf]
  have hd := (((D_smooth i hf).differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)).neg
  refine (DFunLike.congr_fun hd.fderiv (axis i)).trans ?_
  simp [D]

theorem potential_gradient (i : Fin 3) (x : X) :
    Integrable (fun y => G i (x-y) • f y) ∧
    D i (potential f) x = convolve (G i) f x := by
  have hc : ContDiff ℝ ∞ (fun y => f (x-y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport (fun y => f (x-y)) := hk.comp_homeomorph (Homeomorph.subLeft x)
  refine ⟨(integrable_swap _ _ _).mp
    ((G_local i).integrable_smul_right_of_hasCompactSupport hc.continuous hs),?_⟩
  have h := weak_equation i hc hs
  rw [reflected_D hf] at h
  simp only [smul_neg,integral_neg,neg_inj] at h
  exact (potential_directional hf hk [axis i] x).2.trans h

theorem laplacian_potential (x : X) : laplacian (potential f) x = f x := by
  have hc : ContDiff ℝ ∞ (fun y => f (x-y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport (fun y => f (x-y)) := hk.comp_homeomorph (Homeomorph.subLeft x)
  have h := (fundamental hc hs).2
  simp_rw [reflected_laplacian hf,sub_zero] at h
  refine Eq.trans ?_ h
  simp only [laplacian,Finset.smul_sum]
  have hi (i : Fin 3) : Integrable (fun y => N y • D i (D i f) (x-y)) :=
    (potential_directional hf hk [axis i,axis i] x).1
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => (potential_directional hf hk [axis i,axis i] x).2

end Curvature.Elliptic.CZ
