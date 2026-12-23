import Curvature.Optical.PhaseSlab.CapSections
import Curvature.Optical.PhaseSlab.Expansion
import Curvature.Optical.PhaseSlab.ScreenFields
import Curvature.Optical.PhaseSlab.SliceGradient

/-!
# Cap operators of an optical phase

Definition `st:angular:cap-def` on a normal slab. The amplitude is a jointly Borel section of a
Hermitian bundle of finite rank over the slab which is bounded on the cap at every point. The cap
integral is absolutely convergent at every point and defines a Borel section, also on every slice.
The amplitudes `c = b⁻¹τ` and `du` are jointly Borel and their lengths attain a maximum on the cap.
-/

open Bundle Filter IsManifold Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.PhaseSlab

open Angular (Space Sphere ChartPlane σ)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open ClosedData (coords)
open Coarea.Polar (radial)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} (P : PositivePhase D ChartPlane (univ : Set Sphere))

section Amplitudes

variable {P} in
/-- A jointly smooth function is continuous on the slab, up to the caps, and all angles. -/
theorem joint_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × M → Sphere → F} (hf : P.JointFunction f) :
    Continuous fun z : ↥(space J M) × Sphere => f z.1 z.2 :=
  (joint_continuousOn hf).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun z => ⟨z.1.2,mem_univ _⟩

/-- The amplitude `c = b⁻¹τ` is smooth in the point and the angle. -/
theorem joint_amplitude : P.JointFunction (amplitude P) := fun χ hχ ψ hψ => by
  have h1 := joint_b (P := P) χ hχ ψ hψ
  refine (ContDiffOn.mul (h1.inv fun q hq => ?_) (joint_tau P χ hχ ψ hψ)).congr fun q hq => ?_
  · obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
    rw [PositivePhase.functionIn,PositivePhase.base_coords hx,ψ.left_inv hθ.1]
    exact (P.b_pos hp hθ.2).ne'
  · rfl

variable {P} {p : ℝ × M} (hp : p.1 ∈ J.carrier)
include hp

/-- The covector `du = -b⁻¹ g(L,·)` is continuous in the angle at every point of the slab. -/
theorem du_continuous : Continuous fun θ => (diff J (P.phase θ) p : Lin (ℝ × E) ℝ) := by
  have h1 : (fun θ => (diff J (P.phase θ) p : Lin (ℝ × E) ℝ)) =
      fun θ => -((P.b p θ)⁻¹ • D.metric p ((D.n p)⁻¹,normal P p θ)) := funext fun θ => by
    refine ContinuousLinearMap.ext fun X => ?_
    have hL : P.L p θ = ((D.n p)⁻¹,normal P p θ) := Prod.ext (add_zero _) (zero_add _)
    rw [du_pair P hp (mem_univ θ) X,hL]
    rfl
  have h2 : Continuous (P.b p) := continuous_iff_continuousAt.mpr fun θ =>
    (joint_angle joint_b hp (mem_univ θ)).continuousAt
  have h3 : Continuous (normal P p) := continuous_iff_continuousAt.mpr fun θ =>
    (normal_smooth P hp (mem_univ θ)).continuousAt
  rw [h1]
  exact ((h2.inv₀ fun θ => (P.b_pos hp (mem_univ θ)).ne').smul
    ((D.metric p).continuous.comp (continuous_const.prodMk h3))).neg

/-- On slice vectors `du` is the differential of the phase on the slice. -/
theorem du_slice (θ : Sphere) (v : E) :
    diff J (P.phase θ) p (0,v) = mvfderiv 𝓘(ℝ,E) (fun x => P.u (p.1,x,θ)) p.2 v :=
  diff_slice (smooth_phase P (mem_univ θ)) hp D v

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem size_continuous {r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : Continuous fun T : (ℝ × E) [×r]→L[ℝ] F => size D p T := by
  have h1 : (fun T : (ℝ × E) [×r]→L[ℝ] F => size D p T) = fun T =>
      √(∑ I : Fin r → Fin 4, ‖T fun i => observerBasis D p (I i)‖^2) := funext fun T => by
    rw [← size_sq D hp (observerBasis_ortho D hp),Real.sqrt_sq (size_nonneg D _)]
  rw [h1]
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun I _ => ?_)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ × E) F
    fun i => observerBasis D p (I i)).continuous.norm).pow 2

/-- The lengths of `c` and `du` attain their suprema over the cap at every point of the slab. -/
theorem amplitudes_bounded (K : SpectralCap) :
    (∃ θ₀ ∈ K.cap, ∀ θ ∈ K.cap, |amplitude P p θ| ≤ |amplitude P p θ₀|) ∧
    ∃ θ₀ ∈ K.cap, ∀ θ ∈ K.cap,
      size D p (one (diff J (P.phase θ) p)) ≤ size D p (one (diff J (P.phase θ₀) p)) := by
  have h1 : Continuous (amplitude P p) := continuous_iff_continuousAt.mpr fun θ =>
    (joint_angle (joint_amplitude P) hp (mem_univ θ)).continuousAt
  have h2 : Continuous fun θ => size D p (one (diff J (P.phase θ) p)) :=
    (size_continuous hp).comp (one.continuous.comp (du_continuous hp))
  exact ⟨K.cap_compact.exists_isMaxOn ⟨_,K.center_mem⟩ h1.abs.continuousOn,
    K.cap_compact.exists_isMaxOn ⟨_,K.center_mem⟩ h2.continuousOn⟩

omit hp in
/-- The complexification of `du`, a covariant tensor of rank one with complex values. -/
def complexDu (P : PositivePhase D ChartPlane (univ : Set Sphere)) (p : ℝ × M) (θ : Sphere) :
    (ℝ × E) [×1]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousMultilinearMap (one (diff J (P.phase θ) p))

omit hp [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem complexDu_apply (θ : Sphere) (m : Fin 1 → ℝ × E) :
    complexDu P p θ m = ((diff J (P.phase θ) p (m 0) : ℝ) : ℂ) := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Complexification preserves the dual observer length. -/
theorem complexDu_size (θ : Sphere) :
    size D p (complexDu P p θ) = size D p (one (diff J (P.phase θ) p)) := by
  refine (sq_eq_sq₀ (size_nonneg D _) (size_nonneg D _)).mp ?_
  rw [size_sq D hp (observerBasis_ortho D hp),size_sq D hp (observerBasis_ortho D hp)]
  exact Finset.sum_congr rfl fun I _ => congrArg (· ^ 2) (Complex.norm_real _)

end Amplitudes

section Labels

variable {D : NormalSlab J Space Space} (P : PositivePhase D ChartPlane (univ : Set Sphere))

/-- In the normal labels `du` is continuous in the point of the slab, up to the caps, and the
angle. -/
theorem du_joint : Continuous fun z : ↥(space J Space) × Sphere =>
    (diff J (P.phase z.2) z.1 : Lin (ℝ × Space) ℝ) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  let χ : OpenPartialHomeomorph Space Space := .refl Space
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := by
    have h := chart_mem_maximalAtlas (I := 𝓘(ℝ,Space)) (n := ∞) (0:Space)
    rwa [chartAt_self_eq] at h
  let ψ := chartAt ChartPlane z₀.2
  have hψ : ψ ∈ maximalAtlas (𝓡 2) ∞ Sphere := chart_mem_maximalAtlas _
  let G := (P.optics hχ hψ).D (PositivePhase.functionIn χ ψ fun p θ => P.u (p.1,p.2,θ))
  let c (z : ↥(space J Space) × Sphere) : (ℝ × Space) × ChartPlane := (coords χ z.1,ψ z.2)
  let U : Set (↥(space J Space) × Sphere) := {z | z.2 ∈ ψ.source}
  have hU : U ∈ 𝓝 z₀ :=
    (ψ.open_source.preimage continuous_snd).mem_nhds (mem_chart_source ChartPlane z₀.2)
  have hm : MapsTo c U (P.optics hχ hψ).R := fun z hz =>
    P.mem_chart z.1.2.1 (mem_univ _) ⟨hz,mem_univ _⟩
  have he {z : ↥(space J Space) × Sphere} (hz : z ∈ U) :
      (diff J (P.phase z.2) z.1 : Lin (ℝ × Space) ℝ) = G (c z) := by
    have h := (joint_u (P := P)).comp hψ (θ := z.2) ⟨hz,mem_univ _⟩
    refine ContinuousLinearMap.ext fun Z => ?_
    refine (h.diff_value ⟨hz,mem_univ _⟩ hχ z.1.2.1 (mem_univ _) Z).trans ?_
    refine congrArg (G (c z)) (Prod.ext rfl ?_)
    change mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) (id : Space → Space) z.1.1.2 Z.2 = Z.2
    rw [mfderiv_id]
    rfl
  have hG : ContinuousOn G (P.optics hχ hψ).R :=
    (Patch.Smooth.D (joint_u (P := P) χ hχ ψ hψ)).continuousOn
  have hc : ContinuousWithinAt c U z₀ :=
    ((continuous_subtype_val.comp continuous_fst).continuousWithinAt).prodMk
      ((ψ.continuousAt (mem_chart_source ChartPlane z₀.2)).comp continuousAt_snd
        ).continuousWithinAt
  have h1 := (hG (c z₀) (hm (mem_of_mem_nhds hU))).comp hc hm
  exact (h1.congr (fun z hz => he hz) (he (mem_of_mem_nhds hU))).continuousAt hU

/-- The amplitudes `c` and `du`, with their complexifications, are jointly Borel. -/
theorem amplitudes_borel :
    (Measurable fun z : ↥(space J Space) × Sphere => (amplitude P z.1 z.2 : ℂ)) ∧
    ∀ X : ℝ × Space, Measurable fun z : ↥(space J Space) × Sphere =>
      complexDu P z.1 z.2 fun _ => X :=
  ⟨Complex.measurable_ofReal.comp (joint_continuous (joint_amplitude P)).measurable,fun _ =>
    Complex.measurable_ofReal.comp ((du_joint P).clm_apply continuous_const).measurable⟩

end Labels

section Operator

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The phase is Borel in the point of the slab and the angle. -/
theorem phase_borel : Measurable (Function.uncurry fun (p : ↥(space J M)) (θ : Sphere) =>
    P.u (p.1.1,p.1.2,θ)) := (joint_continuous (P := P) joint_u).measurable

/-- Definition `st:angular:cap-def`. The cap integral of a jointly Borel amplitude which is bounded
on the cap at every point is absolutely convergent with the stated bound, equals the integral over
the product, does not depend on the representative and is Borel on the slab and on every slice. -/
theorem cap_operator (K : SpectralCap) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W] {V : ↥(space J M) → Type*}
    [TopologicalSpace (TotalSpace W V)] [∀ p, NormedAddCommGroup (V p)]
    [∀ p, InnerProductSpace ℂ (V p)] [FiberBundle W V] [VectorBundle ℂ W V]
    {a : ∀ p, Sphere → V p} (ha : K.BorelOn W a) (hb : ∀ p, ∃ C, ∀ θ ∈ K.cap, ‖a p θ‖ ≤ C)
    {h : K.data} {f : Space → ℂ} (H : K.Represents h f) :
    let φ (p : ↥(space J M)) (θ : Sphere) : ℝ := P.u (p.1.1,p.1.2,θ)
    (∀ p C, (∀ θ ∈ K.cap, ‖a p θ‖ ≤ C) →
      Integrable (fun z : Sphere × ℝ => SpectralCap.density (φ p) f z.1 z.2 • a p z.1)
        ((σ.restrict K.cap).prod radial) ∧
      ∫⁻ z, ‖SpectralCap.density (φ p) f z.1 z.2 • a p z.1‖ₑ ∂((σ.restrict K.cap).prod radial) ≤
        ENNReal.ofReal (C * (√K.mass * ‖h‖)) ∧
      K.integral (φ p) (a p) f =
        ∫ z, SpectralCap.density (φ p) f z.1 z.2 • a p z.1 ∂((σ.restrict K.cap).prod radial) ∧
      ‖K.integral (φ p) (a p) f‖ ≤ C * (√K.mass * ‖h‖)) ∧
    (∀ p, K.operator (φ p) (a p) h = K.integral (φ p) (a p) f) ∧
    SpectralCap.BorelSection W (fun p => K.integral (φ p) (a p) f) ∧
    ∀ (t : ℝ) (ht : t ∈ J.carrier)
      (e : Trivialization W (TotalSpace.proj : TotalSpace W V → ↥(space J M)))
      [MemTrivializationAtlas e],
      Measurable fun x : {x : M // (⟨(t,x),ht,mem_univ x⟩ : ↥(space J M)) ∈ e.baseSet} =>
        (e ⟨⟨(t,x),ht,mem_univ _⟩,
          K.integral (φ ⟨(t,x),ht,mem_univ _⟩) (a ⟨(t,x),ht,mem_univ _⟩) f⟩).2 := by
  intro φ
  have hφ : Measurable (Function.uncurry φ) := phase_borel P
  have hs := H.section_borel hφ ha hb
  refine ⟨fun p C hC => ⟨H.integrable hφ.of_uncurry_left (ha.fibre p) hC,
    H.absolute hφ.of_uncurry_left (ha.fibre p) hC,(H.fubini hφ.of_uncurry_left (ha.fibre p) hC).1,
    H.integral_norm hφ.of_uncurry_left (ha.fibre p) hC⟩,fun p => H.operator_eq _ _,hs,?_⟩
  intro t ht e _
  have h1 : Measurable fun x : {x : M // (⟨(t,x),ht,mem_univ x⟩ : ↥(space J M)) ∈ e.baseSet} =>
      (⟨⟨(t,x),ht,mem_univ _⟩,x.2⟩ : e.baseSet) :=
    ((measurable_const.prodMk measurable_subtype_coe).subtype_mk).subtype_mk
  exact (hs e).comp h1

/-- For covariant tensor amplitudes the cap integral is bounded in the observer length. -/
theorem cap_operator_size (K : SpectralCap) {r : ℕ} {a : Sphere → (ℝ × E) [×r]→L[ℝ] ℂ}
    {p : ℝ × M} (hp : p.1 ∈ J.carrier) (ha : AEStronglyMeasurable a (σ.restrict K.cap)) {C : ℝ}
    (hC : ∀ θ ∈ K.cap, size D p (a θ) ≤ C) {h : K.data} {f : Space → ℂ} (H : K.Represents h f) :
    size D p (K.integral (fun θ => P.u (p.1,p.2,θ)) a f) ≤ C * (√K.mass * ‖h‖) := by
  let T : ((ℝ × E) [×r]→L[ℝ] ℂ) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin 4) :=
    { toFun := fun F => WithLp.toLp 2 fun I => F fun i => observerBasis D p (I i)
      map_add' := fun F G => rfl
      map_smul' := fun c F => rfl
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I =>
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ × E) ℂ
          fun i => observerBasis D p (I i)).continuous) }
  have hT (F : (ℝ × E) [×r]→L[ℝ] ℂ) : ‖T F‖ = size D p F := by
    refine (sq_eq_sq₀ (norm_nonneg _) (size_nonneg D _)).mp ?_
    rw [size_sq D hp (observerBasis_ortho D hp),EuclideanSpace.norm_sq_eq]
    rfl
  have hi : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun F hF =>
    (size_eq_zero D F).mp (by rw [← hT,hF,norm_zero])
  letI : FiniteDimensional ℂ ((ℝ × E) [×r]→L[ℝ] ℂ) :=
    .of_injective (T : ((ℝ × E) [×r]→L[ℝ] ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin r → Fin 4)) hi
  have hφ : Measurable fun θ : Sphere => P.u (p.1,p.2,θ) :=
    (phase_borel P).of_uncurry_left (x := (⟨p,hp,mem_univ _⟩ : ↥(space J M)))
  rw [← hT]
  exact H.length_le hφ ha hi fun θ hθ => (hT _).trans_le (hC θ hθ)

end Operator

end Curvature.Optical.PhaseSlab
