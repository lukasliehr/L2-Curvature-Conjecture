import Curvature.Weighted.Elliptic.Conjugation.Growth

/-!
# Scalar weak product and chain rules for the coordinate operator

For `st:weighted-elliptic-b:conjugation` (2), keep the two mixed
terms separately until after taking the metric trace.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)
open Mixed (unitIndex)
open RicciCoordinates (Mat raisedGauge)
open Geometric (laplace pair differential)

namespace Profile
variable {Ω : Region} {G : X → Mat 3} {u φ : X → ℝ} {p : ℝ} (P : Profile p)

theorem pair_swap (hG : Geometric.Metric Ω G) {x : X} (hx : x ∈ Ω) (a b : X) :
    pair G x a b = pair G x b a := by
  have hs : ((G x)⁻¹).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hG.positive x hx).inv.isHermitian
  rw [Geometric.pair,Geometric.pair,Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    by rw [hs.apply j i]; ring

theorem laplace_rule (hG : Geometric.Metric Ω G) (hu : LocalSobolev Ω 2 u)
    (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∀ᵐ x ∂vol Ω, laplace Ω G (P.f ∘ φ * u) x =
      P.f (φ x) * laplace Ω G u x + P.d (φ x) *
        (2 * pair G x (differential φ x) (gradient Ω u x) + laplace Ω G φ x * u x) +
        P.dd (φ x) * (pair G x (differential φ x) (differential φ x) * u x) := by
  let f := P.f ∘ φ
  have hf : ContDiffOn ℝ ∞ f Ω := P.smooth.comp_contDiffOn hφ
  have h₀ : ContDiffOn ℝ (↑(2:ℕ) : ℕ∞ω) φ Ω :=
    hφ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have he (i : Fin 3) : (fun x => gradient Ω φ x i) =ᵐ[vol Ω] fun x => fderiv ℝ φ x (axis i) := by
    have hh := derivative_classical h₀ (α := unitIndex i) (by simp)
    rw [mixed_one] at hh
    exact hh
  have hh (i j : Fin 3) : (fun x => hessian Ω φ x i j) =ᵐ[vol Ω]
      fun x => fderiv ℝ (fun y => fderiv ℝ φ y (axis i)) x (axis j) :=
    (derivative_classical h₀ (α := unitIndex i + unitIndex j) (by simp)).trans
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx =>
        mixed_two hφ Ω.isOpen hx _ _)
  obtain ⟨_,h₁,h₂⟩ := hu.weak_product hf
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,ae_all_iff.mpr h₁,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h₂ i),ae_all_iff.mpr he,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with x hx h1 h2 h3 h4
  have hs : ContDiffAt ℝ 2 φ x := by
    simpa using h₀.contDiffAt (Ω.isOpen.mem_nhds hx)
  have hD (i) : gradient Ω (f*u) x i = f x * gradient Ω u x i +
      P.d (φ x) * differential φ x i * u x := by
    refine (h1 i).trans ?_
    dsimp only [f,smul_eq_mul]
    rw [P.chain (hs.differentiableAt (by norm_num))]
    rfl
  have hH (i j) : hessian Ω (f*u) x i j = f x * hessian Ω u x i j +
      P.d (φ x) * differential φ x j * gradient Ω u x i +
      P.d (φ x) * differential φ x i * gradient Ω u x j +
      (P.d (φ x) * hessian Ω φ x i j +
        P.dd (φ x) * differential φ x i * differential φ x j) * u x := by
    refine (h2 i j).trans ?_
    dsimp only [f,smul_eq_mul]
    rw [P.chain (hs.differentiableAt (by norm_num)),P.chain (hs.differentiableAt (by norm_num)),
      P.chain₂ hs,h4 i j]
    rfl
  let H := fun v : X → ℝ => ∑ i, ∑ j, (G x)⁻¹ i j * hessian Ω v x i j
  let D := fun v : X → ℝ => ∑ k, raisedGauge G k x * gradient Ω v x k
  have ht : H (f*u) = f x * H u + P.d (φ x) *
      (pair G x (gradient Ω u x) (differential φ x) +
        pair G x (differential φ x) (gradient Ω u x) + H φ * u x) +
      P.dd (φ x) * (pair G x (differential φ x) (differential φ x) * u x) := by
    simp only [H,Geometric.pair,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hH]
    ring
  have ht' : D (f*u) = f x * D u + P.d (φ x) * D φ * u x := by
    simp only [D,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hφ' : gradient Ω φ x i = differential φ x i := h3 i
    rw [hD,hφ']
    ring
  have hL (v) : laplace Ω G v x = H v - D v := hG.laplace_formula v hx
  rw [pair_swap hG hx (gradient Ω u x) (differential φ x)] at ht
  change laplace Ω G (f*u) x = f x * _ + _ + _
  rw [hL,hL,hL,ht,ht']
  ring

end Profile
end Curvature.Weighted.Elliptic
