import Curvature.Optical.PhaseSlab.Incoming
import Curvature.Optical.PhaseSlab.Screen

/-!
# Transport of the normalized normal increment

Lemma `st:aggregation:w-transport`. For a vector X orthogonal to T one has
`D_X L = χX - g(X,N)ζ - k(N,X)L`. Apply this at the angle ω to `Δ = L_ω - L_ν` and use
`D_L L = -dL` at both angles. Since the normals are unit vectors, `g(Δ,N_ω) = |Δ|²/2`, and the
symmetry of k turns the coefficient of `L_ω` into `g(a_ν,Δ)`.
-/

open Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Aggregation

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab

/-- The spatial row `D_X L = χX - g(X,N)ζ - k(N,X)L` for X orthogonal to T. -/
theorem spatial_row {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {j : Jet V} (h : j.Laws)
    {X : V} (hX : j.g X j.T = 0) :
    j.DL X = j.sharp (j.chi X) - j.g X j.N • j.sharp j.zeta - j.k j.N X • j.L := by
  have h1 : X = j.proj X + j.g X j.N • j.N := by
    have h2 := Jet.Laws.split (j := j) X
    rwa [hX,zero_smul,sub_zero] at h2
  have h2 : j.DL X = j.DL (j.proj X) + j.g X j.N • j.DL j.N := by
    conv_lhs => rw [h1]
    rw [map_add,map_smul]
  have h3 : j.k j.N X = j.kappa X + j.g X j.N * j.delta := by
    conv_lhs => rw [h1]
    rw [map_add,map_smul,smul_eq_mul]
    rfl
  rw [h2,h.horizontal,h.along_N,h3]
  module

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- The slice vector `a_ν = ∇log n - k(N_ν,·)^♯`. -/
def centreAccel (p : ℝ × M) (ν : A) : E :=
  D.grad p P.logn - (D.slice p).inverse (D.k p (Optical.PhaseSlab.normal P p ν))

/-- The difference `Δ = N_ω - N_ν` as a spacetime vector. -/
def normalGap (θ ν : A) (p : ℝ × M) : ℝ × E := P.N p θ - P.N p ν

/-- The normalized increment `w_ω = Λ^{1/2}(N_ω - N_ν)`. -/
def normalIncrement (Λ : ℝ) (θ ν : A) (p : ℝ × M) : ℝ × E := √Λ • normalGap P θ ν p

/-- The endomorphism `𝖡_ν Z = n(-χ_νZ - d_νZ + g(a_ν,Z)L_ν)`. -/
def transportEnd (ν : A) (p : ℝ × M) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  D.n p • (-((D.metric p).inverse.comp (P.jet p ν).chi) -
    (P.jet p ν).d • ContinuousLinearMap.id ℝ (ℝ × E) +
      (D.metric p (0,centreAccel P p ν)).smulRight (P.L p ν))

/-- The vector `R_{ων} = nΛ^{1/2}(-(χ_ω-χ_ν)Δ + g(a_ν,Δ)Δ + ½|Δ|²ζ_ω)`. -/
def transportRemainder (Λ : ℝ) (θ ν : A) (p : ℝ × M) : ℝ × E :=
  (D.n p * √Λ) • (-(chiV P p θ (normalGap P θ ν p) - chiV P p ν (normalGap P θ ν p)) +
    D.metric p (0,centreAccel P p ν) (normalGap P θ ν p) • normalGap P θ ν p +
      (1/2 * D.metric p (normalGap P θ ν p) (normalGap P θ ν p)) • zetaV P p θ)

variable {P} {p : ℝ × M} {θ ν : A}

theorem transportEnd_apply (Z : ℝ × E) : transportEnd P ν p Z = D.n p • (-chiV P p ν Z -
    (P.jet p ν).d • Z + D.metric p (0,centreAccel P p ν) Z • P.L p ν) := rfl

theorem normalGap_L : normalGap P θ ν p = P.L p θ - P.L p ν := (add_sub_add_left_eq_sub _ _ _).symm

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] (hp : p.1 ∈ J.carrier)
include hp

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- `g(a_ν,X) = X(log n) - k(N_ν,X)` for slice vectors X. -/
theorem centreAccel_pair (X : E) : D.metric p (0,centreAccel P p ν) (0,X) =
    diff J P.logn p (0,X) - D.k p (Optical.PhaseSlab.normal P p ν) X := by
  rw [metric_slice]
  have h1 : D.slice p (D.grad p P.logn) X = diff J P.logn p (0,X) := by
    rw [PositivePhase.grad_diff P.smooth_logn hp]
    exact DFunLike.congr_fun ((slice_invertible hp).self_apply_inverse _) X
  have h2 (l : E →L[ℝ] ℝ) : D.slice p ((D.slice p).inverse l) X = l X :=
    DFunLike.congr_fun ((slice_invertible hp).self_apply_inverse _) X
  simp only [centreAccel,map_sub,sub_apply,h1,h2]
  simp

variable (hθ : θ ∈ O) (hν : ν ∈ O)
include hθ hν

/-- The increment is orthogonal to T, `g(Δ,N_ω) = |Δ|²/2`, and the coefficient of `L_ω`. -/
theorem gap_identities : D.metric p (normalGap P θ ν p) (D.T p) = 0 ∧
    D.metric p (normalGap P θ ν p) (P.N p θ) =
      1/2 * D.metric p (normalGap P θ ν p) (normalGap P θ ν p) ∧
    (P.jet p ν).d - (P.jet p θ).d + (P.jet p θ).k (P.N p θ) (normalGap P θ ν p) =
      D.metric p (0,centreAccel P p ν) (normalGap P θ ν p) := by
  have hj := P.laws hp hθ
  have hi := P.laws hp hν
  have h1 : D.metric p (P.N p θ) (P.N p θ) = 1 := hj.NN
  have h2 : D.metric p (P.N p ν) (P.N p ν) = 1 := hi.NN
  have h3 : D.metric p (P.N p ν) (P.N p θ) = D.metric p (P.N p θ) (P.N p ν) := hj.symm _ _
  have h4 : D.metric p (P.N p θ) (D.T p) = 0 := hj.NT
  have h5 : D.metric p (P.N p ν) (D.T p) = 0 := hi.NT
  refine ⟨?_,?_,?_⟩
  · rw [normalGap,map_sub,sub_apply,h4,h5,sub_zero]
  · simp only [normalGap,map_sub,sub_apply,h1,h2,h3]
    ring
  · have h6 : normalGap P θ ν p = ((0:ℝ),
        Optical.PhaseSlab.normal P p θ - Optical.PhaseSlab.normal P p ν) := by
      rw [normalGap]
      exact Prod.ext (sub_zero _) rfl
    have h7 : (P.jet p θ).k (P.N p θ) (P.N p ν) = (P.jet p θ).k (P.N p ν) (P.N p θ) :=
      hj.k_symm hj.TN hi.TN
    have h8 : D.metric p (0,centreAccel P p ν) (normalGap P θ ν p) =
        diff J P.logn p (normalGap P θ ν p) -
          (P.jet p θ).k (P.N p ν) (normalGap P θ ν p) := by
      rw [h6]
      exact centreAccel_pair hp _
    rw [h8]
    simp only [normalGap,map_sub,h7]
    change (P.jet p θ).k (P.N p ν) (P.N p ν) - diff J P.logn p (P.N p ν) -
      ((P.jet p θ).k (P.N p θ) (P.N p θ) - diff J P.logn p (P.N p θ)) + _ = _
    ring

/-- Lemma `st:aggregation:w-transport`, also at the caps: `𝐃_{nL_ν}w_ω = 𝖡_νw_ω + R_{ων}`. -/
theorem normalIncrement_transport (Λ : ℝ) : D.cov p (normalIncrement P Λ θ ν) (D.n p • P.L p ν) =
    transportEnd P ν p (normalIncrement P Λ θ ν p) + transportRemainder P Λ θ ν p := by
  have hj := P.laws hp hθ
  have hi := P.laws hp hν
  obtain ⟨h1,h2,h3⟩ := gap_identities (P := P) hp hθ hν
  have he : normalIncrement P Λ θ ν = fun q => √Λ • P.L q θ + (-√Λ) • P.L q ν := funext fun q => by
    rw [normalIncrement,normalGap_L]
    module
  have hL : P.L p ν = P.L p θ - normalGap P θ ν p := by
    rw [normalGap_L]
    abel
  have h4 : (P.jet p θ).DL (normalGap P θ ν p) = chiV P p θ (normalGap P θ ν p) -
      (1/2 * D.metric p (normalGap P θ ν p) (normalGap P θ ν p)) • zetaV P p θ -
        (P.jet p θ).k (P.N p θ) (normalGap P θ ν p) • P.L p θ := by
    rw [← h2]
    exact spatial_row hj h1
  have h5 : (P.jet p θ).DL (P.L p ν) = -(P.jet p θ).d • P.L p θ -
      (P.jet p θ).DL (normalGap P θ ν p) := by
    conv_lhs => rw [hL]
    rw [map_sub]
    exact congrArg (· - _) hj.generator.1
  have h6 : (P.jet p ν).DL (P.L p ν) = -(P.jet p ν).d • P.L p ν := hi.generator.1
  have h7 : D.cov p (normalIncrement P Λ θ ν) (D.n p • P.L p ν) = D.n p •
      (√Λ • (P.jet p θ).DL (P.L p ν) + (-√Λ) • (P.jet p ν).DL (P.L p ν)) := by
    rw [he,map_smul]
    exact congrArg (D.n p • ·) (cov_combination hp D (P.smooth_L hθ) (P.smooth_L hν) _ _ _)
  have h8 : chiV P p ν (normalIncrement P Λ θ ν p) = √Λ • chiV P p ν (normalGap P θ ν p) := by
    simp only [normalIncrement,chiV,map_smul]
    exact map_smul (D.metric p).inverse _ _
  have h9 : D.metric p (0,centreAccel P p ν) (normalIncrement P Λ θ ν p) =
      √Λ * D.metric p (0,centreAccel P p ν) (normalGap P θ ν p) := by
    rw [normalIncrement,map_smul,smul_eq_mul]
  rw [h7,h5,h4,h6,transportEnd_apply,h8,h9,transportRemainder,← h3,normalIncrement,hL]
  module

end Curvature.Aggregation
