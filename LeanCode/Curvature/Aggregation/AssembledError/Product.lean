import Curvature.Aggregation.AssembledError.Parametric
import Curvature.Optical.PhaseSlab.Calculus.Normal
import Curvature.ProductSlab.Impulse.HalfWave
import Curvature.Strichartz.Parametrix.Pieces

/-!
# The signed half-waves and their classical errors

For `st:zp-s147:errors`. On a smooth normal product `-n²dt²+g_t` with a jointly smooth phase the
annular half-wave `S f = ∫ e^{iλu} f dξ` is smooth through the caps and independent of the
representative. Its error `R f = □ S f` and the differential of the error are smooth, and all
these operators are complex linear on the annular data. The product `[0,S] × ℝ³` with its two
signed phases is `PhaseProduct S`.
-/

open Filter Manifold MeasureTheory Set IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Space Sphere)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff side_unique)
open Optical.NormalData (Event Family Model Sign)
open Optical.Slab (Germ SmoothParam coord side)
open Optical.SlabCalculus (Regular box box_linear box_regular fderivWithin_region first region
  region_unique)
open Restart.Completed.Annular (integrand phaseIntegral waveIntegral waveIntegral_congr
  waveIntegral_eq)
open Sobolev (Domain)
open Strichartz (Annular)

section Waves

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {u : ℝ × M × Sphere → ℝ} {f g : Domain 3 → ℂ} {p : ℝ × M}

/-- The half-wave `S f = ∫ e^{iλu} f dξ` with zero integrand at zero frequency. -/
def halfWave (u : ℝ × M × Sphere → ℝ) (f : Domain 3 → ℂ) : ℝ × M → ℂ := waveIntegral (joined u) f

/-- The classical error `R f = □ S f`. -/
def waveError (D : NormalSlab J E M) (u : ℝ × M × Sphere → ℝ) (f : Domain 3 → ℂ) : ℝ × M → ℂ :=
  box D (halfWave u f)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [InnerProductSpace ℝ E] [ChartedSpace E M]
  [TopologicalSpace M] [NormedAddCommGroup E] in
/-- The half-wave does not depend on the representative. -/
theorem halfWave_congr (h : f =ᵐ[volume] g) : halfWave u f = halfWave u g :=
  waveIntegral_congr h _

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem waveError_congr (D : NormalSlab J E M) (h : f =ᵐ[volume] g) :
    waveError D u f = waveError D u g := by
  rw [waveError,halfWave_congr h,waveError]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A constant amplitude is jointly smooth. -/
theorem param_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    SmoothParam (E × ChartPlane) J.carrier (fun _ : ℝ × M × Sphere => c) := fun _ _ _ _ _ _ =>
  ⟨univ,fun _ => c,isOpen_univ,mem_univ _,contDiffOn_const,.of_forall fun _ => rfl⟩

variable (hu : SmoothParam (E × ChartPlane) J.carrier u)
include hu

/-- The annular half-wave is smooth through both caps. -/
theorem halfWave_param (hf : Annular f) : SmoothParam E J.carrier (halfWave u f) := by
  rw [halfWave,waveIntegral_eq]
  exact phaseIntegral_param (a := fun _ => 1) hu (param_const 1) hf.moment

theorem halfWave_regular (hf : Annular f) (m : ℕ) : Regular E J m (halfWave u f) :=
  .of_smooth (halfWave_param hu hf) m

/-- The error is smooth through both caps. -/
theorem waveError_regular (D : NormalSlab J E M) (hf : Annular f) (m : ℕ) :
    Regular E J m (waveError D u f) :=
  box_regular D (halfWave_regular hu hf (m+2))

omit [FiniteDimensional ℝ E] in
/-- The integrand of an annular half-wave is absolutely integrable at every event. -/
theorem halfWave_integrable (hf : Annular f) (hp : p.1 ∈ J.carrier) :
    Integrable (fun ξ : Domain 3 => if ξ = 0 then 0 else
      Complex.exp (Complex.I * (‖ξ‖:ℂ) * ((joined u (p,unit ξ) : ℝ) : ℂ)) * f ξ) volume := by
  refine ProductSlab.Impulse.wave_integrable (v := fun θ => joined u (p,θ)) ?_ hf.integrable
  have h := (SmoothParam.spatial_prod (E := E) (F := ChartPlane) hu hp).continuous
  exact h.comp (Continuous.prodMk_right p.2)

omit [FiniteDimensional ℝ E] in
theorem halfWave_combine (hf : Annular f) (hg : Annular g) (a b : ℂ) (hp : p.1 ∈ J.carrier) :
    halfWave u (fun ξ => a * f ξ + b * g ξ) p = a * halfWave u f p + b * halfWave u g p := by
  have h₁ := halfWave_integrable hu hf hp
  have h₂ := halfWave_integrable hu hg hp
  change (∫ ξ, _) = a * (∫ ξ, _) + b * ∫ ξ, _
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h₁.const_mul a) (h₂.const_mul b)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  change (if ξ = 0 then _ else _) = a * (if ξ = 0 then _ else _) + b * if ξ = 0 then _ else _
  split_ifs
  · ring
  · ring

end Waves

section Linear

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {v w : ℝ × M → ℂ} {p : ℝ × M}

/-- The real linear map `(z,w) ↦ az + bw`. -/
def combineL (a b : ℂ) : ℂ × ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.mul ℝ ℂ a).comp (.fst ℝ ℂ ℂ)) +
    (ContinuousLinearMap.mul ℝ ℂ b).comp (.snd ℝ ℂ ℂ)

theorem combineL_apply (a b : ℂ) (z : ℂ × ℂ) : combineL a b z = a * z.1 + b * z.2 := rfl

theorem regular_pair {m : ℕ} (hv : Regular E J m v) (hw : Regular E J m w) :
    Regular E J m fun q => (v q,w q) := fun χ hχ => (hv χ hχ).prodMk (hw χ hχ)

theorem regular_combine {m : ℕ} (hv : Regular E J m v) (hw : Regular E J m w) (a b : ℂ) :
    Regular E J m fun q => a * v q + b * w q :=
  (regular_pair hv hw).postcomp (combineL a b)

section Diff

variable [IsManifold 𝓘(ℝ,E) ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function of class `C¹` is differentiable within the slab in the chart at the point. -/
theorem regular_differentiable {v : ℝ × M → F} (hv : Regular E J 1 v) (hp : p.1 ∈ J.carrier) :
    DifferentiableWithinAt ℝ (coord (chartAt E p.2) v) (side J.carrier E)
      (ClosedData.coords (chartAt E p.2) p) := by
  have hz : ClosedData.coords (chartAt E p.2) p ∈ region J (chartAt E p.2) :=
    ⟨hp,(chartAt E p.2).map_source (mem_chart_source E p.2)⟩
  have h := ((hv _ (chart_mem_maximalAtlas p.2)).differentiableOn (by simp)) _ hz
  rw [Optical.SlabCalculus.region_eq] at h
  exact (differentiableWithinAt_inter ((isOpen_univ.prod (chartAt E p.2).open_target).mem_nhds
    ⟨mem_univ _,hz.2⟩)).mp h

/-- The differential is complex linear. -/
theorem diff_combine (hv : Regular E J 1 v) (hw : Regular E J 1 w) (a b : ℂ)
    (hp : p.1 ∈ J.carrier) :
    diff (E := E) J (fun q => a * v q + b * w q) p = a • diff J v p + b • diff J w p := by
  have h₁ := (regular_differentiable hv hp).hasFDerivWithinAt
  have h₂ := (regular_differentiable hw hp).hasFDerivWithinAt
  exact ((h₁.const_mul a).add (h₂.const_mul b)).fderivWithin (side_unique J E _ ⟨hp,mem_univ _⟩)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The differential depends only on the function on the slab. -/
theorem diff_congr {v w : ℝ × M → F} (h : ∀ q : ℝ × M, q.1 ∈ J.carrier → v q = w q)
    (hp : p.1 ∈ J.carrier) : diff (E := E) J v p = diff J w p :=
  fderivWithin_congr (fun _ hz => h _ hz.1) (h _ hp)

end Diff

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] (D : NormalSlab J E M)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The wave operator depends only on the function on the slab. -/
theorem box_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v w : ℝ × M → F}
    (h : ∀ q : ℝ × M, q.1 ∈ J.carrier → v q = w q) (hp : p.1 ∈ J.carrier) :
    box D v p = box D w p := by
  have hz : ClosedData.coords (chartAt E p.2) p ∈ region J (chartAt E p.2) :=
    ⟨hp,(chartAt E p.2).map_source (mem_chart_source E p.2)⟩
  have h₀ : EqOn (coord (chartAt E p.2) v) (coord (chartAt E p.2) w) (region J (chartAt E p.2)) :=
    fun z hz => h _ hz.1
  have h₁ : EqOn (first J (chartAt E p.2) v) (first J (chartAt E p.2) w)
      (region J (chartAt E p.2)) := fun _ hz => fderivWithin_congr h₀ (h₀ hz)
  have h₂ : Optical.SlabCalculus.second J (chartAt E p.2) v (ClosedData.coords (chartAt E p.2) p) =
      Optical.SlabCalculus.second J (chartAt E p.2) w (ClosedData.coords (chartAt E p.2) p) :=
    fderivWithin_congr h₁ (h₁ hz)
  change Optical.SlabCalculus.SlabMetric.waveIn _ _ _ _ _ =
    Optical.SlabCalculus.SlabMetric.waveIn _ _ _ _ _
  simp only [Optical.SlabCalculus.SlabMetric.waveIn,h₁ hz,h₂]

/-- The wave operator is complex linear. -/
theorem box_combine (hv : Regular E J 2 v) (hw : Regular E J 2 w) (a b : ℂ)
    (hp : p.1 ∈ J.carrier) :
    box D (fun q => a * v q + b * w q) p = a * box D v p + b * box D w p := by
  have h := regular_pair hv hw
  have h₁ := box_linear D h (combineL a b) hp
  have h₂ := box_linear D h (.fst ℝ ℂ ℂ) hp
  have h₃ := box_linear D h (.snd ℝ ℂ ℂ) hp
  refine h₁.trans ?_
  rw [combineL_apply]
  exact congrArg₂ (fun y z => a * y + b * z) h₂.symm h₃.symm

variable {u : ℝ × M × Sphere → ℝ} {f g : Domain 3 → ℂ}
    (hu : SmoothParam (E × ChartPlane) J.carrier u) (hf : Annular f) (hg : Annular g)
include hu hf hg

/-- The errors are complex linear on annular data. -/
theorem waveError_combine (a b : ℂ) (hp : p.1 ∈ J.carrier) :
    waveError D u (fun ξ => a * f ξ + b * g ξ) p = a * waveError D u f p + b * waveError D u g p :=
  (box_congr D (fun _ hq => halfWave_combine hu hf hg a b hq) hp).trans
    (box_combine D (halfWave_regular hu hf 2) (halfWave_regular hu hg 2) a b hp)

/-- The differentials of the errors are complex linear on annular data. -/
theorem waveDiff_combine (a b : ℂ) (hp : p.1 ∈ J.carrier) :
    diff (E := E) J (waveError D u fun ξ => a * f ξ + b * g ξ) p =
      a • diff J (waveError D u f) p + b • diff J (waveError D u g) p :=
  (diff_congr (fun _ hq => waveError_combine D hu hf hg a b hq) hp).trans
    (diff_combine (waveError_regular hu D hf 1) (waveError_regular hu D hg 1) a b hp)

end Linear

/-- The data of `st:zp-s147:errors`. The product `-n²dt²+g_t` on `[0,S] × ℝ³`, `0 < S ≤ 1`, is
smooth with `1/2 ≤ n ≤ 1`, and the real phases `u_σ` are jointly smooth with
`Tu_σ = -σ|d_xu_σ|` and nonzero slice gradients. All smoothness is by local extension through both
caps. -/
structure PhaseProduct (S : ℝ) where
  pos : 0 < S
  le_one : S ≤ 1
  slab : NormalSlab (Time.Domain.closedInterval pos) Space Space
  lapse : ∀ t ∈ Icc 0 S, ∀ x, slab.n (t,x) ∈ Icc (1/2 : ℝ) 1
  u : Sign → Family
  smooth : ∀ σ, SmoothParam Model (Icc 0 S) (u σ)
  equation : ∀ σ, ∀ p : Event, p.1 ∈ Icc 0 S → ∀ θ, slab.rate p (fun q => u σ (q.1,q.2,θ)) =
    -σ.val * slab.length p (slab.grad p fun q => u σ (q.1,q.2,θ))
  regular : ∀ σ, ∀ p : Event, p.1 ∈ Icc 0 S → ∀ θ, fderiv ℝ (fun x => u σ (p.1,x,θ)) p.2 ≠ 0

namespace PhaseProduct

variable {S : ℝ} (P : PhaseProduct S)

/-- The time interval `[0,S]`. -/
abbrev times : Time.Domain := Time.Domain.closedInterval P.pos

/-- The signed half-wave `S_σ f = ∫ e^{iλu_σ} f dξ`. -/
def wave (σ : Sign) (f : Domain 3 → ℂ) : Event → ℂ := halfWave (P.u σ) f

/-- The error `R_σ f = □ S_σ f`. -/
def error (σ : Sign) (f : Domain 3 → ℂ) : Event → ℂ := box P.slab (P.wave σ f)

/-- The spacetime differential `d R_σ f`. -/
def errorDiff (σ : Sign) (f : Domain 3 → ℂ) (p : Event) : Event →L[ℝ] ℂ :=
  diff P.times (P.error σ f) p

end PhaseProduct
end Curvature.Aggregation.AssembledError
