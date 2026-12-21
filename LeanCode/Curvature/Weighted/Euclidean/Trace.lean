import Curvature.Weighted.Euclidean.Energy

/-!
# Trace and uniqueness in the homogeneous space

Part 3, `sc:weighted-elliptic:euclidean`. Compact tests identify the
trace as a function. Density in the gradient norm gives uniqueness
for the energy equation even without unweighted L² of the value.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Euclidean

open Sobolev Sobolev.Homogeneous Elliptic.QuotientEnergy


abbrev Hess := Gradient 3 X

variable {G : X → X} {H : X → Hess} {f : X → ℝ} {u v : Energy}

theorem trace_mem (hh : MemLp H 2 volume) : MemLp (Elliptic.laplacian H) 2 volume :=
  memLp_finsetSum (f := fun i x => H x i i) _ fun i _ => (hh.eval_piLp i).eval_piLp i

theorem trace_pair (hh : MemLp H 2 volume) (hd : HasWeakGradient ⊤ G H) (φ : Test ℝ) :
    (∫ x, ⟪G x,classicalGradient φ x⟫) = -(∫ x, Elliptic.laplacian H x * φ x) := by
  have hφ : MemLp φ 2 volume := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  rw [pair_test hd.1]
  simp only [Elliptic.laplacian,Finset.sum_mul]
  erw [integral_finsetSum _ (fun i _ =>
    ((hh.eval_piLp i).eval_piLp i).integrable_mul hφ),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Elliptic.partial_equation
    ((hd.2 i).postcomp (EuclideanSpace.proj i : X →L[ℝ] ℝ)) φ
  rw [Elliptic.vol_top] at h
  change (∫ x, φ x * H x i i) = -(∫ x, testD [axis i] φ x * G x i) at h
  change (∫ x, testD [axis i] φ x * G x i) = -(∫ x, H x i i * φ x)
  simp_rw [mul_comm (H _ i i)]
  rw [h,neg_neg]

theorem trace_iff (hf : MemLp f 2 volume) (hh : MemLp H 2 volume)
    (hd : HasWeakGradient ⊤ G H) : Equation G f ↔ Elliptic.laplacian H =ᵐ[volume] f := by
  constructor
  · intro h
    have hu := trace_mem hh
    have h₀ : Elliptic.laplacian H - f =ᵐ[vol ⊤] 0 := by
      apply test_separation (Ω := ⊤) (((hu.sub hf).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
      intro φ
      have hφ : MemLp φ 2 volume := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
      rw [test_integral_eq]
      simp only [Pi.sub_apply,smul_eq_mul,mul_comm (φ _),sub_mul]
      erw [integral_sub (hu.integrable_mul hφ) (hf.integrable_mul hφ),sub_eq_zero]
      exact neg_injective ((trace_pair hh hd φ).symm.trans (h φ))
    rw [vol_top] at h₀
    exact h₀.mono fun _ hx => sub_eq_zero.mp hx
  · intro h φ
    rw [trace_pair hh hd φ]
    exact congrArg Neg.neg (integral_congr_ae (h.mono fun _ hx => by dsimp only; rw [hx]))

theorem Equation.congr (h : Equation G f) {G' : X → X} {f' : X → ℝ}
    (hg : G =ᵐ[volume] G') (hf : f =ᵐ[volume] f') : Equation G' f' := by
  intro φ
  refine Eq.trans ?_ ((h φ).trans ?_)
  · exact integral_congr_ae (hg.mono fun x hx => by dsimp only; rw [hx])
  · exact congrArg Neg.neg (integral_congr_ae (hf.mono fun x hx => by dsimp only; rw [hx]))

theorem Equation.unique (h : Equation u.gradient f) (h' : Equation v.gradient f) : u = v := by
  let G := ⇑u.gradient - ⇑v.gradient
  have hg : MemLp G 2 volume := (Lp.memLp _).sub (Lp.memLp _)
  have he (φ : Test ℝ) : (∫ x, ⟪G x,classicalGradient φ x⟫) = 0 := by
    simp only [G,Pi.sub_apply,inner_sub_left]
    rw [integral_sub (pair_integrable (Lp.memLp _) (gradient_mem φ))
      (pair_integrable (Lp.memLp _) (gradient_mem φ)),h φ,h' φ,sub_self]
  have hid := extend_test_identity hg he (u-v)
  have hsub : (u-v).gradient = u.gradient - v.gradient := by
    unfold DotH1.gradient
    rw [map_sub]
    rfl
  have heq : G =ᵐ[volume] ⇑(u-v).gradient := by rw [hsub]; exact (Lp.coeFn_sub _ _).symm
  have hz : ⟪(u-v).gradient,(u-v).gradient⟫ = 0 := by
    rw [L2.inner_def,← hid]
    exact integral_congr_ae (heq.mono fun _ hx => by dsimp only; rw [hx])
  exact sub_eq_zero.mp ((DotH1.zero_iff_gradient_zero ℝ _).mpr (inner_self_eq_zero.mp hz))

end Curvature.Weighted.Euclidean
