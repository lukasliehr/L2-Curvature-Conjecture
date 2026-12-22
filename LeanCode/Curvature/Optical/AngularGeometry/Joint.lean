import Curvature.Optical.AngularGeometry.Points
import Curvature.Optical.AngularGeometry.Evaluation

/-!
# Jointly smooth fields and angular differentiation of the connection

`st:fm114-1:angular-product`. A field depending on the point and the angle is jointly smooth when
its components in all product charts are smooth up to the included endpoints. The connection
coefficients do not depend on the angle and the second differential is symmetric, which gives the
product rules for `D_X Y`, `Xf` and the slice gradient at every point of the slab.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {r : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

/-- The point of the slab with given coordinates. -/
def base (χ : OpenPartialHomeomorph M E) (q : (ℝ × E) × G) : ℝ × M := (q.1.1,χ.symm q.1.2)

/-- A function of the point and the angle in charts. -/
def functionIn (χ : OpenPartialHomeomorph M E) (ψ : OpenPartialHomeomorph A G)
    (f : ℝ × M → A → F) (q : (ℝ × E) × G) : F := f (base χ q) (ψ.symm q.2)

/-- The components of a vector field depending on the angle. -/
def vectorIn (χ : OpenPartialHomeomorph M E) (ψ : OpenPartialHomeomorph A G)
    (Y : ℝ × M → A → ℝ × E) (q : (ℝ × E) × G) : ℝ × E :=
  frame χ (base χ q) (Y (base χ q) (ψ.symm q.2))

/-- The components of a covariant tensor field depending on the angle. -/
def tensorIn (χ : OpenPartialHomeomorph M E) (ψ : OpenPartialHomeomorph A G)
    (T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ) (q : (ℝ × E) × G) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  pull (frame χ (base χ q)).inverse (T (base χ q) (ψ.symm q.2))

/-- Jointly smooth functions of the point and the angle. -/
def JointFunction (f : ℝ × M → A → F) : Prop :=
  ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) ψ (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A),
    (P.optics hχ hψ).Smooth (functionIn χ ψ f)

/-- Jointly smooth spacetime vector fields depending on the angle. -/
def JointVector (Y : ℝ × M → A → ℝ × E) : Prop :=
  ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) ψ (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A),
    (P.optics hχ hψ).Smooth (vectorIn χ ψ Y)

/-- Jointly smooth covariant tensor fields depending on the angle. -/
def JointTensor (T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ) : Prop :=
  ∀ χ (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) ψ (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A),
    (P.optics hχ hψ).Smooth (tensorIn χ ψ T)

/-- Jointly smooth covariant screen tensors, written in their projected extensions. -/
structure ScreenField (T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ) : Prop where
  smooth : P.JointTensor T
  screen : ∀ p : ℝ × M, p.1 ∈ J.carrier → ∀ θ ∈ O, pull (P.proj p θ) (T p θ) = T p θ

variable {P} {ψ : OpenPartialHomeomorph A G} {θ : A} {f : ℝ × M → A → F}
    {X Y : ℝ × M → A → ℝ × E} {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [ChartedSpace G A] in
theorem base_coords {χ : OpenPartialHomeomorph M E} {p : ℝ × M} (hx : p.2 ∈ χ.source) (ξ : G) :
    base χ (coords χ p,ξ) = p := Prod.ext rfl (χ.left_inv hx)

theorem JointFunction.comp (h : P.JointFunction f) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    (hθ : θ ∈ ψ.source ∩ O) :
    P.Scalar hψ θ (fun p => f p θ) (fun χ _ => functionIn χ ψ f) where
  smooth χ hχ := h χ hχ ψ hψ
  value χ hχ p hp hx := by rw [functionIn,base_coords hx,ψ.left_inv hθ.1]

theorem JointVector.comp (h : P.JointVector Y) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    (hθ : θ ∈ ψ.source ∩ O) :
    P.Vector hψ θ (fun p => Y p θ) (fun χ _ => vectorIn χ ψ Y) where
  smooth χ hχ := h χ hχ ψ hψ
  value χ hχ p hp hx := by rw [vectorIn,base_coords hx,ψ.left_inv hθ.1]

theorem JointTensor.comp (h : P.JointTensor T) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    (hθ : θ ∈ ψ.source ∩ O) :
    P.Tensor hψ θ (fun p => T p θ) (fun χ _ => tensorIn χ ψ T) where
  smooth χ hχ := h χ hχ ψ hψ
  value χ hχ p hp hx := by
    rw [tensorIn,base_coords hx,ψ.left_inv hθ.1]
    ext m
    simp only [pull_apply,inverse_frame hχ hx]

/-- Fields with smooth expressions in all charts are jointly smooth. -/
theorem JointFunction.of (h : ∀ ψ (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A), ∃ f',
    ∀ θ ∈ ψ.source ∩ O, P.Scalar hψ θ (fun p => f p θ) f') : P.JointFunction f := by
  intro χ hχ ψ hψ
  obtain ⟨f',hf⟩ := h ψ hψ
  rintro q hq
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  refine ((hf θ hθ).smooth χ hχ).congr (fun q hq => ?_) _ hq
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  rw [functionIn,base_coords hx,ψ.left_inv hθ.1]
  exact (hf θ hθ).value χ hχ p hp hx

theorem JointVector.of (h : ∀ ψ (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A), ∃ Y',
    ∀ θ ∈ ψ.source ∩ O, P.Vector hψ θ (fun p => Y p θ) Y') : P.JointVector Y := by
  intro χ hχ ψ hψ
  obtain ⟨Y',hY⟩ := h ψ hψ
  rintro q hq
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  refine ((hY θ hθ).smooth χ hχ).congr (fun q hq => ?_) _ hq
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  rw [vectorIn,base_coords hx,ψ.left_inv hθ.1]
  exact (hY θ hθ).value χ hχ p hp hx

theorem JointTensor.of (h : ∀ ψ (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A), ∃ T',
    ∀ θ ∈ ψ.source ∩ O, P.Tensor hψ θ (fun p => T p θ) T') : P.JointTensor T := by
  intro χ hχ ψ hψ
  obtain ⟨T',hT⟩ := h ψ hψ
  rintro q hq
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  refine ((hT θ hθ).smooth χ hχ).congr (fun q hq => ?_) _ hq
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  rw [tensorIn,base_coords hx,ψ.left_inv hθ.1,(hT θ hθ).value χ hχ p hp hx,pull_inverse hχ hx]

variable [IsManifold 𝓘(ℝ,G) ∞ A]

/-- The components of a screen tensor are a screen tensor of the chart calculus. -/
theorem ScreenField.chart (h : P.ScreenField T) {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) :
    (P.optics hχ hψ).Screen (tensorIn χ ψ T) where
  smooth := h.smooth χ hχ ψ hψ
  bar_eq q hq := by
    obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
    have hc := h.smooth.comp hψ hθ
    have h₁ := (hc.bar hθ).value χ hχ p hp hx
    rw [h.screen p hp θ hθ.2,hc.value χ hχ p hp hx] at h₁
    have h₂ := congrArg (pull (frame χ p).inverse) h₁
    rw [pull_inverse hχ hx,pull_inverse hχ hx] at h₂
    exact h₂.symm

/-! ### Expressions at a fixed point -/

section Fibre

variable {p : ℝ × M} {f' : Components E M G F} {Y' : Components E M G (ℝ × E)}
    {T' : Components E M G ((ℝ × E) [×r]→L[ℝ] ℝ)}

theorem Fibre.of_scalar (h : ∀ θ' ∈ (chartAt G θ).source ∩ O,
    P.Scalar (chart_mem_maximalAtlas θ) θ' (fun p => f p θ') f') (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) : P.Fibre p θ (f p) (f' (preferred_atlas p)) where
  smooth := (h θ (preferred_angle hθ)).smooth _ (preferred_atlas p)
  value θ' hθ' := (h θ' hθ').value _ (preferred_atlas p) p hp (preferred_source p)

theorem Fibre.of_vector (h : ∀ θ' ∈ (chartAt G θ).source ∩ O,
    P.Vector (chart_mem_maximalAtlas θ) θ' (fun p => Y p θ') Y') (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) : P.Fibre p θ (Y p) (Y' (preferred_atlas p)) where
  smooth := (h θ (preferred_angle hθ)).smooth _ (preferred_atlas p)
  value θ' hθ' := by
    have := (h θ' hθ').value _ (preferred_atlas p) p hp (preferred_source p)
    rwa [frame_preferred] at this

theorem Fibre.of_tensor (h : ∀ θ' ∈ (chartAt G θ).source ∩ O,
    P.Tensor (chart_mem_maximalAtlas θ) θ' (fun p => T p θ') T') (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) : P.Fibre p θ (T p) (T' (preferred_atlas p)) where
  smooth := (h θ (preferred_angle hθ)).smooth _ (preferred_atlas p)
  value θ' hθ' := by
    have := (h θ' hθ').value _ (preferred_atlas p) p hp (preferred_source p)
    rwa [frame_id,pull_id] at this

theorem JointFunction.fibre (h : P.JointFunction f) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.Fibre p θ (f p) (functionIn (preferred p) (chartAt G θ) f) :=
  .of_scalar (fun _ hθ' => h.comp (chart_mem_maximalAtlas θ) hθ') hp hθ

theorem JointVector.fibre (h : P.JointVector Y) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.Fibre p θ (Y p) (vectorIn (preferred p) (chartAt G θ) Y) :=
  .of_vector (fun _ hθ' => h.comp (chart_mem_maximalAtlas θ) hθ') hp hθ

theorem JointTensor.fibre (h : P.JointTensor T) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.Fibre p θ (T p) (tensorIn (preferred p) (chartAt G θ) T) :=
  .of_tensor (fun _ hθ' => h.comp (chart_mem_maximalAtlas θ) hθ') hp hθ

end Fibre

/-! ### Angular differentiation in spacetime charts -/

section Product

variable {p : ℝ × M} (ϑ : TangentSpace 𝓘(ℝ,G) θ) {f : ℝ × M → A → ℝ}

/-- `d_ω(D_X Y) = D_{d_ω X} Y + D_X(d_ω Y)`. -/
theorem angular_cov (hX : P.JointVector X) (hY : P.JointVector Y) (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) :
    angular G (fun θ' => D.cov p (fun p' => Y p' θ') (X p θ')) θ ϑ =
      D.cov p (fun p' => Y p' θ) (angular G (X p) θ ϑ) +
        D.cov p (fun p' => angular G (Y p') θ ϑ) (X p θ) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hY' (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) := hY.comp hψ hθ'
  have h := Fibre.of_vector (Y := fun p θ' => D.cov p (fun p' => Y p' θ') (X p θ'))
    (fun θ' hθ' => (hY' θ' hθ').cov hθ' (hX.comp hψ hθ')) hp hθ
  have ha := (Vector.angular (Y := Y) hY' (preferred_angle hθ) ϑ).cov_at hp hθ (X p θ)
  rw [turn_preferred] at ha
  rw [h.angular ϑ hp hθ,(hY' θ (preferred_angle hθ)).cov_at hp hθ,ha,
    (hX.fibre hp hθ).angular ϑ hp hθ,(hX.fibre hp hθ).value θ (preferred_angle hθ)]
  exact LocalMetric.dot_cov (P := (P.optical p θ).toLocalMetric) ϑ
    (hY _ (preferred_atlas p) _ hψ) (hX _ (preferred_atlas p) _ hψ) (mem_point hp hθ)

/-- `d_ω(Xf) = (d_ω X)f + X(d_ω f)`. -/
theorem angular_along (hX : P.JointVector X) (hf : P.JointFunction f) (hp : p.1 ∈ J.carrier)
    (hθ : θ ∈ O) :
    angular G (fun θ' => diff J (fun p' => f p' θ') p (X p θ')) θ ϑ =
      diff J (fun p' => f p' θ) p (angular G (X p) θ ϑ) +
        diff J (fun p' => angular G (f p') θ ϑ) p (X p θ) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hf' (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) := hf.comp hψ hθ'
  have h := Fibre.of_scalar (f := fun p θ' => diff J (fun p' => f p' θ') p (X p θ'))
    (fun θ' hθ' => (hf' θ' hθ').diff hθ' (hX.comp hψ hθ')) hp hθ
  have ha := (Scalar.angular (f := f) hf' (preferred_angle hθ) ϑ).diff_at hp hθ (X p θ)
  rw [turn_preferred] at ha
  rw [h.angular ϑ hp hθ,(hf' θ (preferred_angle hθ)).diff_at hp hθ,ha,
    (hX.fibre hp hθ).angular ϑ hp hθ,(hX.fibre hp hθ).value θ (preferred_angle hθ)]
  exact Patch.dot_along (Θ := G) ϑ (hf _ (preferred_atlas p) _ hψ) (hX _ (preferred_atlas p) _ hψ)
    (mem_point hp hθ)

/-- The slice gradient is the spatial part of the differential, raised with the slice metric. -/
theorem grad_diff {f : ℝ × M → ℝ} (hf : SmoothFunction J E f) (hp : p.1 ∈ J.carrier) :
    D.grad p f = (D.slice p).inverse ((diff J f p).comp (.inr ℝ ℝ E)) := by
  have hχ := preferred_atlas (E := E) p
  have hx := preferred_source (E := E) p
  have hd : DifferentiableWithinAt ℝ (coord (preferred p) f) (side J.carrier E)
      (coords (preferred p) p) :=
    ((hf _ hχ _ (mem_region.mpr ⟨hp,(preferred p).map_source hx⟩)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((isOpen_univ.prod (preferred p).open_target).mem_nhds
        ⟨mem_univ _,(preferred p).map_source hx⟩))).differentiableWithinAt (by simp)
  have hv (v : E) : Atlas.differential hχ hx v = v := congrArg Prod.snd (frame_preferred p (0,v))
  have hs : D.spatialIn (preferred p) (coords (preferred p) p) = D.slice p :=
    ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => by
      have h := D.spatialIn_coords hχ hx u v
      rwa [hv,hv] at h
  have h := D.grad_chart hχ hp hx hd
  rw [hv,hs] at h
  exact h

/-- `d_ω(∇f) = ∇(d_ω f)` for the slice gradient. -/
theorem angular_grad (hf : P.JointFunction f) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    angular G (fun θ' => D.grad p (fun p' => f p' θ')) θ ϑ =
      D.grad p (fun p' => angular G (f p') θ ϑ) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hf' (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) := hf.comp hψ hθ'
  have hs := hf _ (preferred_atlas p) _ hψ
  let C : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] E :=
    (D.slice p).inverse.comp ((ContinuousLinearMap.inr ℝ ℝ E).precomp ℝ)
  have hd (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) : diff J (fun p' => f p' θ') p =
      (P.optical p θ).D (functionIn (preferred p) (chartAt G θ) f)
        (coords (preferred p) p,chartAt G θ θ') := ContinuousLinearMap.ext fun Z => by
    have h := (hf' θ' hθ').diff_value hθ' (preferred_atlas p) hp (preferred_source p) Z
    rwa [frame_preferred] at h
  have h : P.Fibre p θ (fun θ' => D.grad p (fun p' => f p' θ'))
      (fun q => C ((P.optical p θ).D (functionIn (preferred p) (chartAt G θ) f) q)) :=
    ⟨(Patch.Smooth.D hs).clm C,fun θ' hθ' => by
      rw [grad_diff ((hf' θ' hθ').regular hθ') hp,hd θ' hθ']
      rfl⟩
  have ha := Scalar.angular (f := f) hf' (preferred_angle hθ) ϑ
  have hda : diff J (fun p' => angular G (f p') θ ϑ) p =
      (P.optical p θ).D (dot (Θ := G) ϑ (functionIn (preferred p) (chartAt G θ) f))
        (P.point p θ) := ContinuousLinearMap.ext fun Z => by
    have h := ha.diff_at hp hθ Z
    rwa [turn_preferred] at h
  rw [h.angular ϑ hp hθ,grad_diff (ha.regular (preferred_angle hθ)) hp,hda]
  exact Patch.dot_gradient (Θ := G) ϑ (fun _ => C) hs (mem_point hp hθ)

end Product

end Curvature.Optical.AngularGeometry.PositivePhase
