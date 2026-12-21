import Curvature.Weighted.Elliptic.Conjugation.Formula
import Curvature.Weighted.Elliptic.Conjugation.Multiplier
import Curvature.Weighted.Elliptic.Critical.Weak.Charts
import Curvature.Harmonic.Change

/-!
# Intrinsic scalar conjugation identity

`st:weighted-elliptic-b:conjugation` (2). The correction terms use
the manifold weak differential, the smooth logarithmic weight and
the geometric Laplacian. The calculation works for any potential
since the multiplication term commutes with the profile.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Harmonic (metricMatrix)
open Green (pair entries covectorLength)

namespace AtlasData
variable (A : AtlasData hg) {u V : M → ℝ} {p : ℝ} {c : OpenPartialHomeomorph M X}

def B₁ (u : M → ℝ) (x : M) :=
  -2 * pair g (mvfderiv I A.logWeight) (A.differential u) x -
    Harmonic.laplacian hg A.logWeight x * u x

def B₂ (u : M → ℝ) (x : M) :=
  -(covectorLength g (mvfderiv I A.logWeight) x ^ 2) * u x

theorem differential_chart (hu : LocalScalar 2 u) (hc : c ∈ maximalAtlas I ∞ M) :
    gradient (target c) (u ∘ c.symm) =ᵐ[volume.restrict c.target] entries c (A.differential u) :=
  ((hu c hc).of_le (by norm_num : 1 ≤ 2)).gradient_unique
    ⟨(A.differential_weak hu hc 0).source,A.differential_weak hu hc⟩

theorem log_laplacian (hc : c ∈ maximalAtlas I ∞ M) :
    Geometric.laplace (target c) (metricMatrix c g) (A.logWeight ∘ c.symm)
      =ᵐ[volume.restrict c.target] Harmonic.laplacian hg A.logWeight ∘ c.symm := by
  have hd : ContMDiff I 𝓘(ℝ,ℝ) 2 A.logWeight := A.smooth_logWeight.of_le
    (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have he : ContDiffOn ℝ 2 (A.logWeight ∘ c.symm) (target c) :=
    contMDiffOn_iff_contDiffOn.mp (hd.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).of_le
        (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)))
  refine ((Operator.chart_metric hg hc).laplace_classical he).trans ?_
  filter_upwards [ae_restrict_mem c.open_target.measurableSet] with x hx
  obtain ⟨y,hy,rfl⟩ := c.surjOn hx
  rw [Function.comp_apply,c.left_inv hy]
  exact Harmonic.laplace_chart hg hc hy isOpen_univ hd.contMDiffOn (mem_univ _)

theorem log_entries (hc : c ∈ maximalAtlas I ∞ M) {x : X} (hx : x ∈ c.target) :
    Geometric.differential (A.logWeight ∘ c.symm) x =
      entries c (mvfderiv I A.logWeight) x := by
  have he := mfderiv_comp x (A.smooth_logWeight.mdifferentiable (by simp) (c.symm x))
    ((contMDiffAt_symm_of_mem_maximalAtlas hc hx).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  refine PiLp.ext fun i => ?_
  change fderiv ℝ (A.logWeight ∘ c.symm) x (Sobolev.axis i) = _
  rw [he]
  rfl

variable [MeasurableSpace M] [BorelSpace M]

theorem profile_rule (P : Profile p) (V : M → ℝ) (hu : LocalScalar 2 u) :
    ∀ᵐ x ∂A.μ, operator hg V (A.factorFn P * u) x =
      A.factorFn P x * operator hg V u x + P.d (A.logWeight x) * A.B₁ u x +
        P.dd (A.logWeight x) * A.B₂ u x := by
  apply Hilbert.ManifoldEnergy.ae_of_charts hg
  intro c hc
  have hl : ContDiffOn ℝ ∞ (A.logWeight ∘ c.symm) (target c) :=
    contMDiffOn_iff_contDiffOn.mp
      (A.smooth_logWeight.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc))
  filter_upwards [ae_restrict_mem c.open_target.measurableSet,
    operator_chart_any hg (V := V) (A.local_mul P hu) c hc,
    operator_chart_any hg (V := V) hu c hc,
    A.differential_chart hu hc,A.log_laplacian hc,
    P.laplace_rule (Operator.chart_metric hg hc) (hu c hc) hl] with x hx h1 h2 h3 h4 h5
  rw [A.log_entries hc hx,h3,h4,
    ← chart_pair hg hc hx,← chart_pair hg hc hx] at h5
  change operator hg V _ (c.symm x) = -Geometric.laplace (target c) (metricMatrix c g)
    (P.f ∘ (A.logWeight ∘ c.symm) * (u ∘ c.symm)) x + V (c.symm x) *
      (A.factorFn P (c.symm x) * u (c.symm x)) at h1
  change operator hg V _ (c.symm x) = -Geometric.laplace (target c) (metricMatrix c g)
    (u ∘ c.symm) x + V (c.symm x) * u (c.symm x) at h2
  rw [h1,h2,h5,B₁,B₂,Green.covectorLength_sq hg]
  simp only [CoreAtlas.factorFn,Function.comp_apply]
  ring

theorem conjugate (p : ℝ) (V : M → ℝ) (hu : LocalScalar 2 u) :
    A.power (-p) (operator hg V (A.power p u)) =ᵐ[A.μ]
      fun x => operator hg V u x + p * A.B₁ u x + p^2 * A.B₂ u x := by
  have he : A.factorFn (Profile.exponential p) * u = A.power p u := by
    funext x
    rw [Pi.mul_apply,A.factorFn_exp]
    rfl
  have hh := A.profile_rule (Profile.exponential p) V hu
  rw [he] at hh
  filter_upwards [hh] with x hx
  have hw : Real.exp (p * A.logWeight x) = A.w x ^ p := A.factorFn_exp p x
  change A.w x ^ (-p) * operator hg V (A.power p u) x = _
  rw [hx,A.factorFn_exp,Real.rpow_neg (A.w_pos x).le]
  simp only [Profile.exponential,hw]
  have hpos := Real.rpow_pos_of_pos (A.w_pos x) p
  field_simp

end AtlasData
end Curvature.Weighted.Elliptic
