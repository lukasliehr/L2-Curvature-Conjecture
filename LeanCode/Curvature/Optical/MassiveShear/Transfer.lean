import Curvature.Optical.AngularGeometry.CurvatureFields
import Curvature.Optical.AngularGeometry.Joint
import Curvature.Optical.AngularGeometry.ScreenNorm
import Curvature.Optical.MassiveShear.AngularCommutator

/-!
# The two commutators on a slab

For `st:a19-massive-shear:commutators`. The section derivative of a tensor field has the expected
components in every product chart, so the chart formulas for `[D_Z,d_P]` and `[D_ω,d_P]` hold at
every point of the slab, including both caps.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open ClosedData (coords)
open Function (update)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {ψ : OpenPartialHomeomorph A G} {hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A} {p : ℝ × M} {θ : A} {r : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

/-- The components of the section derivative. -/
theorem Tensor.nabla {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} {T' : Components E M G ((ℝ × E) [×r]→L[ℝ] ℝ)}
    (h : P.Tensor hψ θ T T') (hθ : θ ∈ ψ.source ∩ O) :
    P.Tensor hψ θ (P.nabla θ T) (fun _ hχ => (P.optics hχ hψ).nab (T' hχ)) where
  smooth χ hχ := Patch.Smooth.pull LocalOptics.smooth_proj
    (LocalMetric.smooth_grad (P := (P.optics hχ hψ).toLocalMetric)
      (Patch.Smooth.pull LocalOptics.smooth_proj (h.smooth χ hχ)))
  value χ hχ p hp hx := by
    ext m
    rw [nabla_apply,h.DP_value hθ hχ hp hx]
    exact congrArg (fun X => (P.optics hχ hψ).DP (T' hχ) (coords χ p,ψ θ) X
      (fun i => frame χ p (Fin.tail m i))) ((P.jet_chart hχ hψ hp hx hθ).proj (m 0))

theorem Tensor.nabla_at {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ}
    {T' : Components E M G ((ℝ × E) [×r]→L[ℝ] ℝ)}
    (h : P.Tensor (chart_mem_maximalAtlas θ) θ T T') (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    P.nabla θ T p = (P.optical p θ).nab (T' (preferred_atlas p)) (P.point p θ) :=
  (h.nabla (preferred_angle hθ)).at hp

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {F : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ}
include hp hθ

/-- `[D_Z,d_P]F` on screen vectors, for every smooth spacetime field `Z`. -/
theorem commutator_field (hF : P.ScreenField F) {Z : ℝ × M → ℝ × E}
    {Z' : Components E M G (ℝ × E)} (hZ : P.Vector (chart_mem_maximalAtlas θ) θ Z Z') {a : ℝ × E}
    (ha : P.proj p θ a = a) {m : Fin r → ℝ × E} (hm : ∀ i, P.proj p θ (m i) = m i) :
    P.DP θ (P.nabla θ fun p => F p θ) p (Z p) (Fin.cons a m : Fin (r+1) → ℝ × E) -
        P.nabla θ (fun p' => P.DP θ (fun p => F p θ) p' (Z p')) p
          (Fin.cons a m : Fin (r+1) → ℝ × E) =
      -P.DP θ (fun p => F p θ) p (D.cov p Z a - (P.jet p θ).nor (Z p) a) m -
        ∑ i, F p θ (update m i (D.Rop p (Z p) a (m i) +
          ((P.jet p θ).adj (Z p) ((P.jet p θ).nor a (m i)) -
            (P.jet p θ).adj a ((P.jet p θ).nor (Z p) (m i))))) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hθ' := preferred_angle (G := G) hθ
  have h := hF.smooth.comp hψ hθ'
  have hs : (P.optical p θ).Screen (tensorIn (preferred p) (chartAt G θ) F) :=
    hF.chart (preferred_atlas p) hψ
  have hq := mem_point (P := P) hp hθ
  have hv := (hF.smooth.fibre hp hθ).value θ hθ'
  rw [proj_at (P := P) hp hθ] at ha
  simp only [proj_at (P := P) hp hθ] at hm
  rw [(h.nabla hθ').DP_at hp hθ,(h.DP hθ' hZ).nabla_at hp hθ,h.DP_at hp hθ,hZ.cov_at hp hθ,
    hZ.at hp,jet_at (P := P) hp hθ,hv]
  have hd (X : ℝ × E) : (P.optical p θ).DP (tensorIn (preferred p) (chartAt G θ) F)
      (P.point p θ) X m = (P.optical p θ).toLocalMetric.covT
        (tensorIn (preferred p) (chartAt G θ) F) (P.point p θ) X m := by
    rw [LocalOptics.DP_eq hs hq,pull_eq _ hm]
  rw [hd]
  exact LocalOptics.commutator_screen (Θ := G) hs hq (hZ.smooth _ (preferred_atlas p)) ha hm

variable (ϑ : TangentSpace 𝓘(ℝ,G) θ)

/-- `[D_ω,d_P]F` on screen vectors. -/
theorem commutator_angle (hF : P.ScreenField F) {a : ℝ × E} (ha : P.proj p θ a = a)
    {m : Fin r → ℝ × E} (hm : ∀ i, P.proj p θ (m i) = m i) :
    P.dang p (fun θ' => P.nabla θ' (fun p' => F p' θ') p) θ ϑ
        (Fin.cons a m : Fin (r+1) → ℝ × E) -
      P.nabla θ (fun p' => P.dang p' (F p') θ ϑ) p (Fin.cons a m : Fin (r+1) → ℝ × E) =
      -(D.metric p a (P.W p θ ϑ) * P.DP θ (fun p => F p θ) p (P.N p θ) m) +
        ∑ i, (D.metric p (m i) (P.W p θ ϑ) *
            F p θ (update m i (D.sharp p ((P.jet p θ).theta a))) -
          (P.jet p θ).theta a (m i) * F p θ (update m i (P.W p θ ϑ))) := by
  have hψ : chartAt G θ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A := chart_mem_maximalAtlas θ
  have hθ' := preferred_angle (G := G) hθ
  have h (θ' : A) (hθ' : θ' ∈ (chartAt G θ).source ∩ O) := hF.smooth.comp hψ hθ'
  have hs : (P.optical p θ).Screen (tensorIn (preferred p) (chartAt G θ) F) :=
    hF.chart (preferred_atlas p) hψ
  have hq := mem_point (P := P) hp hθ
  have hv := (hF.smooth.fibre hp hθ).value θ hθ'
  have h₁ := Fibre.of_tensor (T := fun p θ' => P.nabla θ' (fun p' => F p' θ') p)
    (fun θ' hθ' => (h θ' hθ').nabla hθ') hp hθ
  have h₂ := (Tensor.dang (T := F) h hθ' ϑ).nabla_at hp hθ
  rw [turn_preferred] at h₂
  rw [proj_at (P := P) hp hθ] at ha
  simp only [proj_at (P := P) hp hθ] at hm
  have hsh : D.sharp p ((P.jet p θ).theta a) = (P.jet p θ).sharp ((P.jet p θ).theta a) := rfl
  rw [h₁.dang ϑ hp hθ,h₂,(h θ hθ').DP_at hp hθ,W_at ϑ hp hθ,N_at hp hθ,hsh,
    jet_at (P := P) hp hθ,hv,metric_at (P := P) hp hθ]
  exact LocalOptics.angular_screen (Θ := G) ϑ hs hq ha hm

end Curvature.Optical.AngularGeometry.PositivePhase
