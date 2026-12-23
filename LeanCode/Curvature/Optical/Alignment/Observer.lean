import Curvature.Optical.Alignment.Cap
import Curvature.Optical.Alignment.Component
import Curvature.Optical.PhaseSlab.SliceConnection
import Curvature.Optical.PhaseSlab.Weak

/-!
# The parts of the observer derivative of the angular derivative of the normal

The two comparisons stated in Definition `st:fd115-3:data`. An orthonormal frame of the screen
extends by T and N to an observer frame, so restriction and projection to the screen only discard
squares. On a single slice the tangential part of the derivative in a smooth local extension is the
Levi-Civita derivative of the slice metric. So the length of `∇W` is at most the observer length of
`𝐃W` for every extension.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt identifyPlane)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open PhaseSlab (ScreenFrame covE covE_projection covE_slice exists_frame size_sq)
open PhaseSlab.SliceTangent (form)

variable {Λ S : ℝ} {J : Time.Domain} {D : NormalSlab J Space Space} {p : Event} {r : ℕ}

/-- Restriction and projection of all slots to the screen do not increase the observer length. -/
theorem size_project (P : SpherePhase D) (hp : p.1 ∈ J.carrier) (θ : Sphere)
    (F : (ℝ × Space) [×r]→L[ℝ] ℝ) :
    PhaseSlab.size D p (Optical.AngularGeometry.pull (P.proj p θ) F) ≤ PhaseSlab.size D p F := by
  obtain ⟨e,he⟩ := exists_frame P hp (mem_univ θ)
  obtain ⟨b,h0,h1,h2,h3,hb⟩ := he.extend P hp (mem_univ θ)
  have hl := P.laws hp (mem_univ θ)
  have hc (i : Fin 4) : P.proj p θ (b i) = b i ∨ P.proj p θ (b i) = 0 :=
    match i with
    | 0 => .inr ((congrArg _ h0).trans hl.proj_T)
    | 1 => .inr ((congrArg _ h1).trans hl.proj_N)
    | 2 => .inl (h2.symm ▸ PhaseSlab.proj_of_mem P (he.mem 0))
    | 3 => .inl (h3.symm ▸ PhaseSlab.proj_of_mem P (he.mem 1))
  refine (sq_le_sq₀ (PhaseSlab.size_nonneg _ _) (PhaseSlab.size_nonneg _ _)).mp ?_
  rw [size_sq D hp hb,size_sq D hp hb]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Optical.AngularGeometry.pull_apply]
  by_cases h : ∀ i, P.proj p θ (b (I i)) = b (I i)
  · rw [funext h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [F.map_coord_zero i ((hc (I i)).resolve_left hi),norm_zero,zero_pow two_ne_zero]
    exact sq_nonneg _

/-- The screen part of `𝐃W`, with the direction restricted and the value projected, is bounded by
the full observer length of item 4 of `st:fd115-3:data`. -/
theorem Background.screen_gradient_le (B : Background Λ S) (σ : Sign) (θ : Sphere)
    (v : planeAt θ) (hp : p.1 ∈ Icc 0 S) : PhaseSlab.size B.datum.slab p
      (Optical.AngularGeometry.pull ((B.datum.phase σ).proj p θ) (B.gradientW σ θ v p)) ≤
        B.lengthW σ θ v p :=
  size_project (B.datum.phase σ) hp θ (B.gradientW σ θ v p)

/-- The tangential part of the derivative along the slice is the derivative of the slice. -/
theorem slice_derivative (hp : p.1 ∈ J.carrier) {Y : Event → Space}
    (hY : SmoothVector J fun q => ((0:ℝ),Y q)) (u w : Space) :
    D.metric p (D.cov p (fun q => ((0:ℝ),Y q)) (0,u)) (0,w) =
      D.slice p (PhaseSlab.nabla D hp (fun x => Y (p.1,x)) p.2 u) w := by
  rw [← covE_slice D hp hY u,PhaseSlab.metric_slice,mul_zero,zero_add]
  rfl

/-- On the slice at time zero the length of `∇W` is at most the observer length of `𝐃W` in any
smooth local extension of the product and of W. -/
theorem CapBackground.lengthW_le_observer (B : CapBackground Λ) (σ : Sign) (θ : Sphere)
    (v : planeAt θ) (h₀ : (0:ℝ) ∈ J.carrier) (hg : D.h 0 = B.g) {Y : Event → Space}
    (hY : SmoothVector J fun q => ((0:ℝ),Y q)) (hW : ∀ x, Y (0,x) = B.W σ θ v x) (x : Space) :
    B.lengthW σ θ v x ≤ PhaseSlab.size D ((0,x) : Event)
      (two ((D.metric (0,x)).comp (D.cov (0,x) fun q => ((0:ℝ),Y q)))) := by
  have hs (u w : Space) : D.slice ((0,x) : Event) u w = form B.g x u w :=
    congrArg (fun g : BilinearField 𝓘(ℝ,Space) Space => form g x u w) hg
  have hl : LinearIndependent ℝ fun i : Fin 3 => B.E i x := by
    refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
    have h := congrArg (fun w => form B.g x w (B.E l x)) hc
    simpa [map_sum,B.ortho] using h
  let b := basisOfLinearIndependentOfCardEqFinrank hl (by simp)
  have hb (i : Fin 3) : b i = B.E i x := by simp [b]
  have h₁ (u w : Space) : D.metric ((0,x) : Event) (D.cov (0,x) (fun q => ((0:ℝ),Y q)) (0,u))
      (0,w) = form B.g x ((B.phase σ).nabla (fun q => (B.phase σ).W q θ v) x u) w := by
    rw [slice_derivative (p := ((0,x) : Event)) h₀ hY u w,hs]
    refine congrArg (fun a : Space => form B.g x a w) ?_
    have h₂ : (fun y => Y (0,y)) = fun q => (B.phase σ).W q θ v := funext hW
    change (D.riemannian 0 h₀).toSmoothMetric.vectorDerivative (fun y => Y (0,y)) x u =
      (B.phase σ).metric.toSmoothMetric.vectorDerivative (fun q => (B.phase σ).W q θ v) x u
    rw [h₂]
    have h₃ : ∀ {g g' : BilinearField 𝓘(ℝ,Space) Space} (h : IsRiemannian 𝓘(ℝ,Space) g)
        (h' : IsRiemannian 𝓘(ℝ,Space) g'), g = g' → ∀ Z : Space → Space,
          h.toSmoothMetric.vectorDerivative Z x u = h'.toSmoothMetric.vectorDerivative Z x u := by
      rintro g g' h h' rfl Z
      rfl
    exact h₃ (D.riemannian 0 h₀) (B.phase σ).metric hg _
  refine Real.sqrt_le_iff.mpr ⟨PhaseSlab.size_nonneg _ _,?_⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun I _ => ?_)) (slice_components_le D
    (p := ((0,x) : Event)) h₀ (c := b) (fun i l => ?_) _)
  · rw [hb,hb]
    exact congrArg (· ^ 2) (h₁ (B.E I.1 x) (B.E I.2 x)).symm
  · rw [hb,hb]
    exact (hs _ _).trans (B.ortho x i l)

end Curvature.Optical.Alignment
