import Curvature.Geometry.Optical.Bundle

/-!
# Screen covariant derivatives

Definition 10.57 (st:geometry:optical-def). Differentiate in the
unprojected spacetime direction. The tensor formula uses a projected
extension and includes the correction for any other smooth extension.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField
open Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {q : ℕ} {F G : Field E M 0 q} {X : Fin q → TangentField E M}
    {Y Z : TangentField E M} {p : M}

local notation "I" => 𝓘(ℝ,E)

def vectorDerivative (Z Y : TangentField E M) : TangentField E M := s.project (hg.cov Z Y)

theorem isVector_derivative (hZ : SmoothOn Z U) (hY : s.IsVector Y) :
    s.IsVector (s.vectorDerivative Z Y) :=
  s.isVector_project (hg.cov_smooth s.isOpen hZ hY.1)

theorem vectorDerivative_smul (f : M → ℝ) (Z Y : TangentField E M) (p : M) :
    s.vectorDerivative (f • Z) Y p = f p • s.vectorDerivative Z Y p := by
  change (s.fibre p).proj (hg.vectorDerivative Y p (f p • Z p)) = _
  rw [map_smul, map_smul]
  rfl

/-- Input the canonical projected extension of a screen form. The output
also represents the extension, so differentiation can be iterated. -/
def derivative (b : Basis ι ℝ E) (Z : TangentField E M) (F : Field E M 0 q) :
    Field E M 0 q := s.projectForm (covAlong b hg Z F)

theorem isForm_derivative (hZ : SmoothOn Z U) (hF : s.IsForm b F) :
    s.IsForm b (s.derivative b Z F) :=
  s.isForm_project (smooth_covAlong hg s.isOpen hZ hF.1)

theorem derivative_smul (b : Basis ι ℝ E) (f : M → ℝ) (Z : TangentField E M)
    (F : Field E M 0 q) (p : M) :
    s.derivative b (f • Z) F p = f p • s.derivative b Z F p := by
  have he : covAlong b hg (f • Z) F p = f p • covAlong b hg Z F p := by
    change covAt b hg F p (f p • Z p) = f p • covAt b hg F p (Z p)
    apply (components (preferred b p) 0 q).injective
    funext ij
    simp only [covAt, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply]
    exact (directionForm b g (chartAt E p) F (chartAt E p p) ij.1 ij.2).map_smul _ _
  unfold derivative projectForm
  rw [he, map_smul]

theorem derivative_on (b : Basis ι ℝ E) (Z : TangentField E M) (F : Field E M 0 q)
    {v : Fin q → TangentSpace I p} (hv : ∀ i, v i ∈ (s.fibre p).plane) :
    value (s.derivative b Z F p) v = value (covAlong b hg Z F p) v :=
  s.projectForm_on _ hv

theorem derivative_scalar (b : Basis ι ℝ E) (Z : TangentField E M)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) (hp : p ∈ U) :
    s.derivative b Z (scalar E f) p = scalar E (Curvature.act Z f) p := by
  letI := tangent_finite I p
  unfold derivative projectForm
  rw [Screen.projectForm_scalar, covAlong_scalar hg b Z s.isOpen hp hf]

theorem derivative_value (hp : p ∈ U) (hF : s.IsForm b F) (Z : TangentField E M)
    (hX : ∀ i, s.IsVector (X i)) :
    value (s.derivative b Z F p) (fun i => X i p) =
      Curvature.act Z (fun x => value (F x) (fun i => X i x)) p -
        ∑ i, value (F p) (Function.update (fun j => X j p) i (s.vectorDerivative Z (X i) p)) := by
  rw [s.derivative_on b Z F (fun i => (hX i).2 p hp),
    covAlong_value hg s.isOpen hp hF.1 Z (fun i => (hX i).1)]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  let w := Function.update (fun j => X j p) i (hg.cov Z (X i) p)
  have he : value (F p) w = value (F p) ((s.fibre p).proj ∘ w) :=
    (congrArg (fun A => value A w) (hF.2 p hp).symm).trans (s.projectForm_value _ _ _)
  refine he.trans (congrArg (value (F p)) ?_)
  funext j
  by_cases h : j = i
  · subst j
    simp only [w, Function.comp_apply, Function.update_self, vectorDerivative, project]
  · simp only [w, Function.comp_apply, Function.update_of_ne h,
      (s.fibre p).proj_eq ((hX j).2 p hp)]

/-- Agreement only on screen tuples does not imply equality of the
restricted derivatives. The discrepancy sees the normal parts of the
derivatives of the test fields. -/
theorem derivative_extension (hp : p ∈ U) (hF : s.IsForm b F) (hG : RegularOn b ∞ G U)
    (he : ∀ x ∈ U, ∀ w : Fin q → TangentSpace I x,
      (∀ i, w i ∈ (s.fibre x).plane) → value (G x) w = value (F x) w)
    (Z : TangentField E M) (hX : ∀ i, s.IsVector (X i)) :
    value (covAlong b hg Z G p) (fun i => X i p) -
        value (s.derivative b Z F p) (fun i => X i p) =
      -∑ i, value (G p - F p) (Function.update (fun j => X j p) i
        (hg.cov Z (X i) p - s.vectorDerivative Z (X i) p)) := by
  letI := tangent_finite I p
  have heq : (fun x => value (G x) (fun i => X i x)) =ᶠ[𝓝 p]
      (fun x => value (F x) (fun i => X i x)) := by
    filter_upwards [s.isOpen.mem_nhds hp] with x hx using
      he _ hx _ (fun i => (hX i).2 x hx)
  have ha : Curvature.act Z (fun x => value (G x) (fun i => X i x)) p =
      Curvature.act Z (fun x => value (F x) (fun i => X i x)) p :=
    DFunLike.congr_fun (heq.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (Z p)
  rw [s.derivative_on b Z F (fun i => (hX i).2 p hp),
    covAlong_value hg s.isOpen hp hG Z (fun i => (hX i).1),
    covAlong_value hg s.isOpen hp hF.1 Z (fun i => (hX i).1), ha,
    sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w := Function.update (fun j => X j p) i (s.vectorDerivative Z (X i) p)
  have hw (j) : w j ∈ (s.fibre p).plane := by
    by_cases h : j = i
    · subst j
      rw [show w i = _ from Function.update_self _ _ _]
      exact (s.validAt hp).proj_mem _
    · rw [show w j = _ from Function.update_of_ne h _ _]
      exact (hX j).2 p hp
  have hzero : value (G p - F p) w = 0 := by
    rw [value, map_sub]
    exact sub_eq_zero.mpr (he _ hp _ hw)
  rw [value_update_sub, hzero, sub_zero]
  simp only [value, map_sub, neg_sub]

end Curvature.Optical.ScreenField
