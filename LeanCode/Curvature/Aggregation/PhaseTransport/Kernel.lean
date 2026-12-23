import Curvature.Aggregation.NormalTransport
import Curvature.Aggregation.Synthesis
import Curvature.Aggregation.Caps

/-!
# The fields of the energy derivative along a centre generator

Definitions for Lemma `st:aggregation:phase`. All tensors are lowered with the spacetime metric, so
`w^{⊗k}` is the covariant tensor `m ↦ ∏ g(w,mᵢ)` and an endomorphism of the slots acts through its
metric adjoint. The covariant derivative acts on complex tensors through their real and imaginary
parts.
-/

open Set Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PhaseTransport

open Spectral
open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Chart (Lin slotAction slotAction_apply)
open Function (update)

section Tensors

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {r : ℕ}

/-- The complexification of a real covariant tensor. -/
def cx : (V [×r]→L[ℝ] ℝ) →L[ℝ] (V [×r]→L[ℝ] ℂ) :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r => V) ℝ ℂ Complex.ofRealCLM

/-- The real part of a complex covariant tensor. -/
def reT : (V [×r]→L[ℝ] ℂ) →L[ℝ] (V [×r]→L[ℝ] ℝ) :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r => V) ℂ ℝ Complex.reCLM

/-- The imaginary part of a complex covariant tensor. -/
def imT : (V [×r]→L[ℝ] ℂ) →L[ℝ] (V [×r]→L[ℝ] ℝ) :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r => V) ℂ ℝ Complex.imCLM

theorem cx_apply (T : V [×r]→L[ℝ] ℝ) (m : Fin r → V) : cx T m = (T m : ℂ) := rfl

theorem reT_apply (T : V [×r]→L[ℝ] ℂ) (m : Fin r → V) : reT T m = (T m).re := rfl

theorem imT_apply (T : V [×r]→L[ℝ] ℂ) (m : Fin r → V) : imT T m = (T m).im := rfl

theorem split (T : V [×r]→L[ℝ] ℂ) : cx (reT T) + Complex.I • cx (imT T) = T := by
  ext m
  change ((T m).re : ℂ) + Complex.I * ((T m).im : ℂ) = T m
  rw [mul_comm]
  exact Complex.re_add_im _

/-- The product `m ↦ ∏ αᵢ(mᵢ)` of covectors. -/
def prodCov (α : Fin r → V →L[ℝ] ℝ) : V [×r]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap α

theorem prodCov_apply (α : Fin r → V →L[ℝ] ℝ) (m : Fin r → V) :
    prodCov α m = ∏ i, α i (m i) := rfl

/-- The product depends smoothly on the covectors. -/
theorem prodCov_smooth : ContDiff ℝ ∞ (prodCov (V := V) (r := r)) :=
  (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ (fun _ : Fin r => V)
    (fun _ : Fin r => ℝ) ℝ).contDiff.clm_apply contDiff_const

/-- The sum over the slots of a tensor with an endomorphism in one slot. -/
def slotSum (B : V →L[ℝ] V) (F : V [×r]→L[ℝ] W) : V [×r]→L[ℝ] W :=
  ∑ i, F.compContinuousLinearMap (update (fun _ => .id ℝ V) i B)

theorem slotSum_apply (B : V →L[ℝ] V) (F : V [×r]→L[ℝ] W) (m : Fin r → V) :
    slotSum B F m = ∑ i, F (update m i (B (m i))) := by
  rw [slotSum,sum_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg F (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne hj]
    rfl

/-- On complexified tensors this is the action of the covariant derivative. -/
theorem slotSum_cx (B : V →L[ℝ] V) (T : V [×r]→L[ℝ] ℝ) :
    slotSum B (cx T) = cx (slotAction (E := V) r B T) := by
  ext m
  rw [slotSum_apply,cx_apply,slotAction_apply,Complex.ofReal_sum]
  rfl

/-- A covector acts on one slot of a product of equal covectors. -/
theorem prodCov_update (α β : V →L[ℝ] ℝ) (i : Fin r) (m : Fin r → V) :
    prodCov (update (fun _ => α) i β) m = β (m i) * ∏ j ∈ Finset.univ.erase i, α (m j) := by
  rw [prodCov_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  exact congrArg (β (m i) * ·) (Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

theorem prodCov_slot (α : V →L[ℝ] ℝ) (i : Fin r) (m : Fin r → V) (Z : V) :
    prodCov (fun _ => α) (update m i Z) = α Z * ∏ j ∈ Finset.univ.erase i, α (m j) := by
  rw [prodCov_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  exact congrArg (α Z * ·) (Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

end Tensors

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] {D : NormalSlab J E M} {r : ℕ}

section Metric

variable [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℝ × M}

variable (D) in
/-- The metric adjoint `g(B†X,Z) = g(X,BZ)` of an endomorphism. -/
def metricAdjoint (p : ℝ × M) (B : Lin (ℝ × E) (ℝ × E)) : Lin (ℝ × E) (ℝ × E) :=
  (D.metric p).inverse.comp
    (((ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) ℝ).flip B).comp (D.metric p))

theorem metric_invertible (hp : p.1 ∈ J.carrier) : (D.metric p).IsInvertible := by
  have h1 := D.metricIn_invertible (z := ClosedData.coords (preferred p) p)
    ⟨hp,(preferred p).map_source (preferred_source p)⟩ (preferred_atlas p)
  have h2 : D.metricIn (preferred p) (ClosedData.coords (preferred p) p) = D.metric p :=
    ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => by
      have h3 := D.metricIn_frame (preferred_atlas p) (preferred_source p) X Y
      rwa [frame_preferred,frame_preferred] at h3
  rwa [h2] at h1

theorem metricAdjoint_pair (hp : p.1 ∈ J.carrier) (B : Lin (ℝ × E) (ℝ × E)) (X Z : ℝ × E) :
    D.metric p (metricAdjoint D p B X) Z = D.metric p X (B Z) :=
  DFunLike.congr_fun ((metric_invertible hp).self_apply_inverse _) Z

variable (D) in
/-- The covariant derivative of a complex tensor, by the real connection. -/
def covC (p : ℝ × M) (U : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ) (X : ℝ × E) : (ℝ × E) [×r]→L[ℝ] ℂ :=
  cx (D.covT p (fun q => reT (U q)) X) + Complex.I • cx (D.covT p (fun q => imT (U q)) X)

/-- The components of a complex tensor in a product chart. -/
def repC (χ : OpenPartialHomeomorph M E) (U : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℂ) (z : ℝ × E) :
    (ℝ × E) [×r]→L[ℝ] ℂ :=
  (U (z.1,χ.symm z.2)).compContinuousLinearMap fun _ => (frame χ (z.1,χ.symm z.2)).inverse

end Metric

variable (P : PositivePhase D ChartPlane (univ : Set Sphere)) (Λ : ℝ) (ν : Sphere)
    (G : ℝ × M → Sphere → ℝ) (h : Space → ℂ)

/-- The covector `g(w_ω,·)` of the normalized increment. -/
def slope (p : ℝ × M) (θ : Sphere) : (ℝ × E) →L[ℝ] ℝ := D.metric p (normalIncrement P Λ θ ν p)

/-- The kernel `J_ω w_ω^{⊗k}`. -/
def kernel (p : ℝ × M) (θ : Sphere) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  G p θ • prodCov fun _ => slope P Λ ν p θ

/-- The kernel `𝓔_{J,k}`: the derivative of the symbol along `n(N_ν-N_ω)` and the vector `R_{ων}` in
one of the slots. -/
def remainder (p : ℝ × M) (θ : Sphere) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  (D.n p * diff J (fun q => G q θ) p (P.N p ν - P.N p θ)) • prodCov (fun _ => slope P Λ ν p θ) +
    G p θ • ∑ i, prodCov (update (fun _ => slope P Λ ν p θ) i
      (D.metric p (transportRemainder P Λ θ ν p)))

/-- The tensor integral `U = A_{J w^{⊗k}}h`. -/
def wave (p : ℝ × M) : (ℝ × E) [×r]→L[ℝ] ℂ :=
  field P (fun p θ => cx (kernel P Λ ν G p θ)) h p

/-- The datum `(|ξ|/Λ)h`. -/
def radialDatum (ξ : Space) : ℂ := ((‖ξ‖/Λ : ℝ) : ℂ) * h ξ

/-- The source `F` of the transport equation. -/
def source (p : ℝ × M) : (ℝ × E) [×r]→L[ℝ] ℂ :=
  (D.n p : ℂ) • wave P Λ ν (fun p θ => diff J (fun q => G q θ) p (P.L p θ)) h p +
    (Complex.I * (D.n p : ℂ) / 2) • wave P Λ ν (fun p θ => G p θ * (P.b p θ)⁻¹ *
      D.metric p (normalIncrement P Λ θ ν p) (normalIncrement P Λ θ ν p)) (radialDatum Λ h) p +
    field P (fun p θ => cx (remainder P Λ ν G p θ)) h p

/-- The right side `V = 𝖡_ν^{[k]}U + F`. -/
def rate (p : ℝ × M) : (ℝ × E) [×r]→L[ℝ] ℂ :=
  slotSum (metricAdjoint D p (transportEnd P ν p)) (wave P Λ ν G h p) + source P Λ ν G h p

end Curvature.Aggregation.PhaseTransport
