import Curvature.Optical.AngularGeometry.Algebra
import Curvature.Optical.MassiveShear.AngularGradient.Velocity
import Curvature.Optical.MassiveShear.Localized

/-!
# The full angular derivative of a screen tensor

For Theorem `st:a19-shear-sector:comparison`. The extension of a screen tensor vanishes on the
normal `N`, which moves with the velocity `W` in the angle. So the full angular derivative is the
projected derivative and one term with `W` for each slot. In the angle-independent spatial frame of
the buffer the length of these terms is at most the speed `|W|` times the length of the tensor.
-/

open Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Comparison

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Space Sphere planeAt)
open Buffer (SliceFrame)
open Function (update)
open Sharp (X)

/-- The full angular derivative of a screen tensor in a chart is the projected one minus the action
of the normal and its velocity. -/
theorem dot_action {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ} {q : V × Θ} {r : ℕ}
    {F : V × Θ → V [×r]→L[ℝ] ℝ} (hF : P.Screen F) (hq : q ∈ P.R) (ϑ : Θ) : dot ϑ F q =
      P.dang ϑ F q - action (P.g q.1 (P.N q)) (P.g q.1 (P.W ϑ q)) (P.W ϑ q) (P.N q) (F q) := by
  ext m
  rw [sub_apply,action_apply,LocalOptics.dot_split ϑ hF hq m]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [hF.zero hq m i (LocalOptics.proj_N hq),mul_zero,sub_zero,P.symm _ hq.1 (m i)]

variable {S : ℝ} {G : Geometry S} {r : ℕ} {T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : G.phase.ScreenField T) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere)
include hp

include hT in
/-- The full angular derivative has one normal term for each slot. -/
theorem angular_full (ϑ : TangentSpace 𝓘(ℝ,X) θ) : AngularGeometry.angular X (T p) θ ϑ =
    G.phase.dang p (T p) θ ϑ - action (G.slab.metric p (G.phase.N p θ))
      (G.slab.metric p (G.phase.W p θ ϑ)) (G.phase.W p θ ϑ) (G.phase.N p θ) (T p θ) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hf := hT.smooth.fibre hp hθ
  rw [hf.angular ϑ hp hθ,hf.dang ϑ hp hθ,metric_at (P := G.phase) hp hθ,N_at hp hθ,W_at ϑ hp hθ,
    hf.value θ (preferred_angle hθ)]
  exact dot_action (Θ := X) (hT.chart (preferred_atlas p) (chart_mem_maximalAtlas θ))
    (mem_point hp hθ) ϑ

/-- A horizontal vector in the spatial frame of the buffer. -/
theorem horizontal (F : SliceFrame G.slab) {Y : ℝ × Space} (hY : Y.1 = 0) :
    Y = ∑ i, G.slab.metric p Y ((0:ℝ),F.E i p) • ((0:ℝ),F.E i p) ∧
      rowLength (fun i => G.slab.metric p Y ((0:ℝ),F.E i p)) = √(G.slab.metric p Y Y) := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  have h (i : Fin 3) : G.slab.metric p Y ((0:ℝ),F.E i p) = c.repr Y.2 i := by
    rw [PhaseSlab.metric_slice,← hc i,← ho.coord]
    simp
  constructor
  · simp only [h]
    refine Prod.ext ?_ ?_
    · simp [hY,Prod.fst_sum]
    · conv_lhs => rw [← c.sum_repr Y.2]
      simp [Prod.snd_sum,hc]
  · rw [rowLength,PhaseSlab.metric_slice,hY]
    simp only [h,mul_zero,zero_add]
    exact congrArg Real.sqrt (ho.squared Y.2).symm

include hT in
/-- The length of the full angular derivative in the angle-independent spatial frame. -/
theorem angular_length (F : SliceFrame G.slab) (ϑ : planeAt θ) :
    spatialLength F p (AngularGeometry.angular X (T p) θ (direction θ ϑ)) ≤
      G.phase.size p θ (G.phase.dang p (T p) θ (direction θ ϑ)) +
        2*r*G.speed ϑ p * G.phase.size p θ (T p θ) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h₁ := horizontal hp F (Y := G.phase.W p θ (direction θ ϑ))
    (G.velocity_time (direction θ ϑ) hp)
  have h₂ := horizontal hp F (Y := G.phase.N p θ) rfl
  have h₃ : G.slab.metric p (G.phase.N p θ) (G.phase.N p θ) = 1 := (G.phase.laws hp hθ).NN
  have h₄ := frameLength_action (fun i => ((0:ℝ),F.E i p)) h₁.1 h₂.1 (T p θ)
  rw [h₁.2,h₂.2,h₃,Real.sqrt_one,mul_one,← G.speed_eq ϑ hp] at h₄
  rw [angular_full hT hp θ,← spatialLength_screen F hp (hT.screen p hp θ hθ),
    ← spatialLength_screen F hp ((dang_tensor hT hθ (direction θ ϑ)).screen p hp)]
  exact (frameLength_sub _ _ _).trans (add_le_add_right h₄ _)

end Curvature.Optical.MassiveShear.Comparison
