import Curvature.Aggregation.AssembledError.CovectorSpace
import Curvature.Aggregation.PhaseTransport.Kernel
import Curvature.Aggregation.SignedPrefix.Physical
import Curvature.Aggregation.SpectralSum.SlabField
import Curvature.Optical.Buffer.Angular.SymbolArrays

/-!
# The symbols of the physical error

For Definition `st:fd147-1:operators`. On the closed slab the phase, the lapse `b`, the wave
coefficient `c = □u`, the normal `N`, the expansion `τ` and the products `a_r = χ₀cβ^r`,
`f_r = χ₀τβ^r` and `b⁻¹f_r` are smooth jointly with the angle, up to both caps, and so are the
components of `N` in an adapted frame. The identities `f_r = -b a_r`, `b⁻¹f_r = -a_r`,
`∂_v u = -b⁻¹ g(N,v)` and `𝐠⁻¹(du,du) = -(Tu)² + |d_x u|² = 0` hold up to the caps.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.SignedPrefix

open Angular (Space Sphere)
open AssembledError (diffSquare sliceFrame)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (SliceFrame vector_contDiff)
open Optical.Lapse.FixedExterior (ExteriorPhase outside)
open PhaseTransport (metric_invertible)
open SpectralSum (SmoothAmp closedSlab spaceD)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- The symbol `a_r = χ₀ c β^r` with `c = □u` and `β = b - 1`. -/
def aSymbol (r : ℕ) (x : ℝ × Space) (θ : Sphere) : ℝ :=
  C.χ₀ x.2 * X.wave x θ * (X.b x θ - 1) ^ r

/-! ### Smoothness up to both caps -/

/-- On the whole slices the chosen phase satisfies the hypotheses on the phase in the exterior
lemma. -/
theorem wholePhase : ExteriorPhase X.datum.slab (normalEnd (-1)) X.phase.u (-1) where
  chart := normalEnd_atlas _
  range := rfl
  smooth := (jointOn_of_param (J := X.time) (Optical.Slab.product_iff.mpr
    fun χ hχ ψ hψ t ht x hx θ hθ => X.phase.smooth χ hχ ψ hψ t ht x hx θ
      ⟨hθ,mem_univ θ⟩)).mono fun _ h => ⟨h.1,mem_univ _⟩
  equation q hq _ θ := X.phase.equation q hq θ (mem_univ θ)
  positive q hq _ θ := X.phase.positive q hq θ (mem_univ θ)

theorem whole_region :
    Optical.SlabCalculus.region X.time (normalEnd (-1)) = closedSlab S := by
  have h : outside (-1) = univ := eq_univ_of_forall fun x => by
    change (-1:ℝ) < ‖x‖
    linarith [norm_nonneg x]
  change Icc 0 S ×ˢ outside (-1) = Icc 0 S ×ˢ univ
  rw [h]

theorem phase_smooth : SmoothAmp S fun x θ => X.phase.u (x.1,x.2,θ) := by
  have h := X.wholePhase.smooth
  rw [X.whole_region] at h
  exact h

theorem lapse_smooth : SmoothAmp S X.b := by
  have h := X.wholePhase.lapse_joint
  rw [X.whole_region] at h
  exact h

theorem wave_smooth : SmoothAmp S X.wave := by
  have h := X.wholePhase.wave_joint
  rw [X.whole_region] at h
  exact h

theorem cutoff_smooth : SmoothAmp S fun x _ => C.χ₀ x.2 :=
  .of_space (C.smooth.comp contDiff_snd).contDiffOn

theorem aSymbol_smooth (r : ℕ) : SmoothAmp S (X.aSymbol r) :=
  ((cutoff_smooth (C := C)).mul X.wave_smooth).mul ((X.lapse_smooth.add (.const (-1))).pow r)

section Point

variable {x : ℝ × Space} (hx : x.1 ∈ Icc 0 S) (θ : Sphere)
include hx

/-- `|b - 1| ≤ 1/128 = κ/2`, so that `1/2 ≤ b ≤ 2`. -/
theorem lapse_near : |X.b x θ - 1| ≤ 1/64/2 ∧ 1/2 ≤ X.b x θ ∧ X.b x θ ≤ 2 := by
  have h := X.near x hx θ
  have h' := abs_le.mp h
  refine ⟨h,?_,?_⟩
  · change 1/2 ≤ (increasing X.datum X.branch).b x θ
    linarith [h'.1]
  · change (increasing X.datum X.branch).b x θ ≤ 2
    linarith [h'.2]

theorem lapse_pos : 0 < X.b x θ := by linarith [(X.lapse_near hx θ).2.1]

theorem tau_wave : X.tau x θ = -(X.b x θ * X.wave x θ) := by
  rw [X.wave_eq hx θ,mul_neg,neg_neg,mul_inv_cancel_left₀ (X.lapse_pos hx θ).ne']

/-- `f_r = -b a_r`, also at `r = 0`. -/
theorem f_eq (r : ℕ) : X.f r x θ = -(X.b x θ * X.aSymbol r x θ) := by
  rw [f,aSymbol,X.tau_wave hx θ]
  ring

/-- `b⁻¹ f_r = -a_r`. -/
theorem amplitude_eq (r : ℕ) : X.amplitude r x θ = -X.aSymbol r x θ := X.amplitude_wave hx r θ

/-- The spatial derivatives of the phase, `∂_v u = -b⁻¹ g(N,v)`. -/
theorem phase_slope (v : Space) : spaceD (fun y => X.phase.u (y.1,y.2,θ)) x v =
    -((X.b x θ)⁻¹ * X.datum.slab.slice x (X.N x θ) v) := by
  have h1 : X.datum.slab.slice x (X.datum.slab.grad x (X.phase.phase θ)) v =
      spaceD (fun y => X.phase.u (y.1,y.2,θ)) x v := by
    exact (X.datum.slab.grad_pair (p := x) hx (X.phase.phase θ) v).trans
      (congrArg (fun L : Space →L[ℝ] ℝ => L v) mfderiv_eq_fderiv)
  have h2 : X.N x θ = -(X.b x θ • X.datum.slab.grad x (X.phase.phase θ)) :=
    (X.optical hx θ).2.2.2.1
  rw [h2,← h1,map_neg,map_smul]
  change _ = -((X.b x θ)⁻¹ * -(X.b x θ * _))
  rw [mul_neg,neg_neg,inv_mul_cancel_left₀ (X.lapse_pos hx θ).ne']
  rfl

/-- The eikonal equation `𝐠⁻¹(du,du) = -(Tu)² + |d_x u|² = 0`. -/
theorem eikonal : diffSquare X.datum.slab (X.phase.phase θ) x = 0 ∧
    -(X.datum.slab.rate x (X.phase.phase θ)) ^ 2 +
      X.datum.slab.length x (X.datum.slab.grad x (X.phase.phase θ)) ^ 2 = 0 := by
  have hd : diff X.time (X.phase.phase θ) x =
      X.datum.slab.metric x (-(X.b x θ)⁻¹ • X.L x θ) := ContinuousLinearMap.ext fun Y => by
    rw [Optical.PhaseSlab.du_pair X.phase hx (mem_univ θ),map_smul,smul_apply,smul_eq_mul,neg_mul]
    rfl
  have hL : X.datum.slab.metric x (X.L x θ) (X.L x θ) = 0 := (X.phase.laws hx (mem_univ θ)).LL
  refine ⟨?_,by rw [(X.optical hx θ).1]; ring⟩
  rw [diffSquare,hd,(metric_invertible hx).inverse_apply_self,map_smul,map_smul,smul_apply,hL,
    smul_zero,smul_zero]

end Point

theorem tau_smooth : SmoothAmp S X.tau :=
  (X.lapse_smooth.mul X.wave_smooth).neg.congr fun _ hx θ => X.tau_wave hx θ

theorem f_smooth (r : ℕ) : SmoothAmp S (X.f r) :=
  (X.lapse_smooth.mul (X.aSymbol_smooth r)).neg.congr fun _ hx θ => X.f_eq hx θ r

theorem amplitude_smooth (r : ℕ) : SmoothAmp S (X.amplitude r) :=
  (X.aSymbol_smooth r).neg.congr fun _ hx θ => X.amplitude_eq hx θ r

/-- The covector `g(N,·)` is a smooth amplitude. -/
theorem conormal_smooth : SmoothAmp S fun x θ => X.datum.slab.slice x (X.N x θ) :=
  (X.lapse_smooth.smul (X.phase_smooth.spaceD X.datum.pos)).neg.congr fun x hx θ => by
    refine ContinuousLinearMap.ext fun v => ?_
    change _ = -(X.b x θ * spaceD (fun y => X.phase.u (y.1,y.2,θ)) x v)
    rw [X.phase_slope hx θ v,mul_neg,neg_neg,mul_inv_cancel_left₀ (X.lapse_pos hx θ).ne']

section Frame

variable (F : SliceFrame X.datum.slab)

theorem frame_contDiff (k : Fin 3) : ContDiffOn ℝ ∞ (F.E k) (closedSlab S) :=
  contDiff_snd.comp_contDiffOn (vector_contDiff (F.smooth k))

/-- The components `g(N,E_k)` in an adapted frame are smooth amplitudes. -/
theorem component_smooth (k : Fin 3) :
    SmoothAmp S fun x θ => X.datum.slab.slice x (X.N x θ) (F.E k x) :=
  X.conormal_smooth.apply (.of_space (X.frame_contDiff F k))

end Frame

/-- The normal, in its Cartesian components, is a smooth amplitude. -/
theorem normal_smooth : SmoothAmp S X.N := by
  let F := sliceFrame X.datum.slab
  exact (SmoothAmp.sum (s := Finset.univ) fun k _ => (X.component_smooth F k).smul
    (.of_space (X.frame_contDiff F k))).congr fun x hx θ => F.expand hx (X.N x θ)

end Curvature.Aggregation.SignedPrefix
