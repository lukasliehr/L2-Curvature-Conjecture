import Curvature.Aggregation.AssembledError.Moment
import Curvature.Strichartz.Parametrix.Derivatives

/-!
# The error identities for data with an absolute moment

`st:fm147-1:classical-moment`. Let u be jointly smooth on a smooth normal product `J × Σ` by local
extension through both caps, with `𝐠⁻¹(du,du) = 0`. If `∫(1+λ)³|f| dξ < ∞` then `P[f] = A₁f` is
`C³` up to the caps, and with `c = □u` and `h = λf`

  `□P[f] = iA_c h`,  `d□P[f] = iA_{dc}h - A_{c du}(λh)`.
-/

open Filter Manifold MeasureTheory Metric Set IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Sphere)
open Initial.Differentiate (unit)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff side_unique)
open Optical.ClosedData (coords)
open Optical.Slab (SmoothParam coord side)
open Optical.SlabCalculus (Regular box first region region_unique)
open Restart.Completed.Annular (integrand phaseIntegral)
open Sobolev (Domain)
open Strichartz (radialPower radialPower_moment radialPower_radialPower)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (D : NormalSlab J E M) {u : ℝ × M × Sphere → ℝ} {f : Domain 3 → ℂ} {p : ℝ × M}

/-- The amplitude `c = □u`, the wave operator at a fixed angle. -/
def boxAmplitude (D : NormalSlab J E M) (u : ℝ × M × Sphere → ℝ) (q : ℝ × M × Sphere) : ℝ :=
  box D (fun p => u (p.1,p.2,q.2.2)) (q.1,q.2.1)

/-- The complex covector amplitude `da`, the spacetime differential at a fixed angle. -/
def covectorAmplitude (J : Time.Domain) (a : ℝ × M × Sphere → ℝ) (q : ℝ × M × Sphere) :
    ℝ × E →L[ℝ] ℂ := Complex.ofRealCLM.comp (angleDiff J a q)

/-- The eikonal equation `𝐠⁻¹(du,du) = 0` at every angle, on the closed slab. -/
def Eikonal (D : NormalSlab J E M) (u : ℝ × M × Sphere → ℝ) : Prop :=
  ∀ p : ℝ × M, p.1 ∈ J.carrier → ∀ θ, diffSquare D (fun q => u (q.1,q.2,θ)) p = 0

variable (hu : SmoothParam (E × ChartPlane) J.carrier u)
include hu

/-- The amplitude `c = □u` is jointly smooth by local extension through the caps. -/
theorem boxAmplitude_param : SmoothParam (E × ChartPlane) J.carrier (boxAmplitude D u) :=
  box_param D hu

omit hu [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem param_complex {a : ℝ × M × Sphere → ℝ} (ha : SmoothParam (E × ChartPlane) J.carrier a) :
    SmoothParam (E × ChartPlane) J.carrier fun q => (a q : ℂ) := fun χ hχ t ht x hx =>
  (ha χ hχ t ht x hx).postcomp ⟨ht,mem_univ _⟩ isOpen_univ (mem_univ _)
    Complex.ofRealCLM.contDiff.contDiffOn

/-- The covector amplitudes are continuous in the angle. -/
theorem covectorAmplitude_continuous (hp : p.1 ∈ J.carrier) :
    Continuous fun θ => covectorAmplitude (E := E) J u (p.1,p.2,θ) :=
  (ContinuousLinearMap.compL ℝ (ℝ × E) ℝ ℂ Complex.ofRealCLM).continuous.comp
    (angleDiff_continuous hu hp)

/-- With m moments the half-wave is of class `C^m` up to the caps. -/
theorem halfWave_moment {m : ℕ} (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ m • f ξ) volume) :
    Regular E J m (halfWave u f) := by
  rw [halfWave_operator,phaseOperator_scalar]
  exact (phaseIntegral_jet hu (param_const (1:ℂ)) hf).1

/-- The local extensions of the half-wave through the caps. -/
theorem halfWave_extension {m : ℕ} (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ m • f ξ) volume)
    {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {z : ℝ × E}
    (hz : z ∈ region J χ) : ∃ (O : Set (ℝ × E)) (g : ℝ × E → ℂ), IsOpen O ∧ z ∈ O ∧
      ContDiffOn ℝ m g O ∧ EqOn g (coord χ (halfWave u f)) (region J χ ∩ O) := by
  obtain ⟨O,G,hO,hzO,hG,he⟩ := exists_slab_model hu (param_const (1:ℂ)) (m := m)
    (Restart.Completed.Annular.lower_moments hf) hχ hz
  refine ⟨O,fun w => ∫ ξ, G w ξ,hO,hzO,hG.contDiffOn hO,fun w hw => ?_⟩
  rw [halfWave_operator,phaseOperator_scalar]
  exact integral_congr_ae (.of_forall fun ξ => he w hw ξ)

omit hu in
theorem frequency_integrand (φ : Sphere → ℝ) (a : Sphere → ℂ) (g : Domain 3 → ℂ) {ξ : Domain 3}
    (hξ : ξ ≠ 0) : Spectral.integrand φ a g ξ = phaseExp ‖ξ‖ (g ξ) (φ (unit ξ)) * a (unit ξ) := by
  rw [Spectral.integrand_apply _ _ _ hξ,smul_eq_mul,phaseExp]

variable (hn : Eikonal D u)
include hn

/-- The wave operator of one frequency. -/
theorem box_frequency (hp : p.1 ∈ J.carrier) (ξ : Domain 3) :
    box D (fun q => integrand (joined u) (joined fun _ => (1:ℂ)) f q ξ) p =
      Complex.I * Spectral.integrand (fun θ => u (p.1,p.2,θ))
        (fun θ => (boxAmplitude D u (p.1,p.2,θ) : ℂ)) (radialPower 1 f) ξ := by
  by_cases hξ : ξ = 0
  · rw [hξ,Spectral.integrand_origin,mul_zero]
    have h : (fun q : ℝ × M => integrand (joined u) (joined fun _ => (1:ℂ)) f q 0) =
        fun q => (0 : ℂ →L[ℝ] ℂ) 0 := funext fun q => if_pos rfl
    rw [h]
    have h₀ : Regular E J 2 fun _ : ℝ × M => (0:ℂ) := fun _ _ => contDiffOn_const
    exact Optical.SlabCalculus.box_linear D h₀ (0 : ℂ →L[ℝ] ℂ) hp
  · have h : (fun q : ℝ × M => integrand (joined u) (joined fun _ => (1:ℂ)) f q ξ) =
        fun q => phaseExp ‖ξ‖ (f ξ) (u (q.1,q.2,unit ξ)) := by
      funext q
      refine (if_neg hξ).trans ?_
      change Complex.exp (Complex.I * (‖ξ‖:ℂ) * (u (q.1,q.2,unit ξ) : ℂ)) * 1 * f ξ = _
      rw [phaseExp,Complex.ofReal_mul,mul_one,mul_assoc]
    rw [h,box_phaseExp D (.of_smooth (param_angle hu (unit ξ)) 2) hp,hn p hp,
      frequency_integrand _ _ _ hξ]
    change _ * (_ * _ * ((boxAmplitude D u (p.1,p.2,unit ξ) : ℝ) : ℂ) - _) = _
    simp only [phaseExp,radialPower]
    push_cast
    ring

/-- `□P[f] = iA_c h` with `c = □u` and `h = λf`. -/
theorem box_halfWave (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ 2 • f ξ) volume)
    (hp : p.1 ∈ J.carrier) : box D (halfWave u f) p =
      Complex.I * phaseOperator u (fun q => (boxAmplitude D u q : ℂ)) (radialPower 1 f) p := by
  rw [halfWave_operator,phaseOperator_scalar]
  have hj := (phaseIntegral_jet hu (param_const (1:ℂ)) hf).2 _
    (chart_mem_maximalAtlas p.2) _ (preferred_region (E := E) hp)
  rw [(box_integral D hp hj).2,phaseOperator,Spectral.synthesis,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ξ => box_frequency D hu hn hp ξ)

omit hn [FiniteDimensional ℝ E] in
/-- The differential of one frequency of `A_a g`. -/
theorem diff_frequency {a : ℝ × M × Sphere → ℝ} (ha : SmoothParam (E × ChartPlane) J.carrier a)
    (g : Domain 3 → ℂ) (hp : p.1 ∈ J.carrier) (ξ : Domain 3) :
    first J (chartAt E p.2) (fun q => integrand (joined u) (joined fun q => (a q : ℂ)) g q ξ)
        (coords (chartAt E p.2) p) =
      Spectral.integrand (fun θ => u (p.1,p.2,θ))
          (fun θ => covectorAmplitude (E := E) J a (p.1,p.2,θ)) g ξ +
        Complex.I • Spectral.integrand (fun θ => u (p.1,p.2,θ))
          (fun θ => (a (p.1,p.2,θ) : ℂ) • covectorAmplitude (E := E) J u (p.1,p.2,θ))
            (radialPower 1 g) ξ := by
  have hz := preferred_region (E := E) hp
  by_cases hξ : ξ = 0
  · have h₀ : Complex.I • (0 : ℝ × E →L[ℝ] ℂ) = 0 := ContinuousLinearMap.ext fun _ => mul_zero _
    rw [hξ,Spectral.integrand_origin,Spectral.integrand_origin,h₀,add_zero]
    have h : coord (chartAt E p.2) (fun q : ℝ × M =>
        integrand (joined u) (joined fun q => (a q : ℂ)) g q 0) = fun _ => (0:ℂ) :=
      funext fun q => if_pos rfl
    rw [first,h]
    exact fderivWithin_const_apply _
  · have hχ : chartAt E p.2 ∈ maximalAtlas 𝓘(ℝ,E) ∞ M := chart_mem_maximalAtlas p.2
    have h : (fun q : ℝ × M => integrand (joined u) (joined fun q => (a q : ℂ)) g q ξ) =
        fun q => phaseExp ‖ξ‖ (g ξ) (u (q.1,q.2,unit ξ)) * (a (q.1,q.2,unit ξ) : ℂ) := by
      funext q
      refine (if_neg hξ).trans ?_
      change Complex.exp (Complex.I * (‖ξ‖:ℂ) * (u (q.1,q.2,unit ξ) : ℂ)) *
        (a (q.1,q.2,unit ξ) : ℂ) * g ξ = _
      rw [phaseExp,Complex.ofReal_mul,mul_assoc Complex.I]
      ring
    have h₁ := phaseExp_first (.of_smooth (param_angle hu (unit ξ)) 1) hχ hz ‖ξ‖ (g ξ)
    have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt _
      (((Regular.of_smooth (param_angle ha (unit ξ)) 1 _ hχ).differentiableOn (by simp) _
        hz).hasFDerivWithinAt)
    have h₃ := (h₁.mul h₂).fderivWithin (region_unique _ hz)
    have hw (b : ℝ × M × Sphere → ℝ) : coord (chartAt E p.2)
        (fun q : ℝ × M => b (q.1,q.2,unit ξ)) (coords (chartAt E p.2) p) = b (p.1,p.2,unit ξ) :=
      NormalSlab.coord_apply (mem_chart_source E p.2) fun q : ℝ × M => b (q.1,q.2,unit ξ)
    rw [h]
    refine h₃.trans (ContinuousLinearMap.ext fun X => ?_)
    have e₁ : first J (chartAt E p.2) (fun q : ℝ × M => u (q.1,q.2,unit ξ))
        (coords (chartAt E p.2) p) X = angleDiff J u (p.1,p.2,unit ξ) X :=
      DFunLike.congr_fun (first_preferred (E := E) (fun q : ℝ × M => u (q.1,q.2,unit ξ)) hp) X
    have e₂ : first J (chartAt E p.2) (fun q : ℝ × M => a (q.1,q.2,unit ξ))
        (coords (chartAt E p.2) p) X = angleDiff J a (p.1,p.2,unit ξ) X :=
      DFunLike.congr_fun (first_preferred (E := E) (fun q : ℝ × M => a (q.1,q.2,unit ξ)) hp) X
    rw [Spectral.integrand_apply _ _ _ hξ,Spectral.integrand_apply _ _ _ hξ]
    change phaseExp ‖ξ‖ (g ξ) (coord (chartAt E p.2) (fun q : ℝ × M => u (q.1,q.2,unit ξ))
          (coords (chartAt E p.2) p)) *
        ((first J (chartAt E p.2) (fun q : ℝ × M => a (q.1,q.2,unit ξ))
          (coords (chartAt E p.2) p) X : ℝ) : ℂ) +
      ((coord (chartAt E p.2) (fun q : ℝ × M => a (q.1,q.2,unit ξ))
          (coords (chartAt E p.2) p) : ℝ) : ℂ) *
        ((Complex.I * (‖ξ‖:ℂ) * phaseExp ‖ξ‖ (g ξ) (coord (chartAt E p.2)
          (fun q : ℝ × M => u (q.1,q.2,unit ξ)) (coords (chartAt E p.2) p))) *
          ((first J (chartAt E p.2) (fun q : ℝ × M => u (q.1,q.2,unit ξ))
            (coords (chartAt E p.2) p) X : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((‖ξ‖ * u (p.1,p.2,unit ξ) : ℝ) : ℂ)) * g ξ) *
          ((angleDiff J a (p.1,p.2,unit ξ) X : ℝ) : ℂ) +
        Complex.I * ((Complex.exp (Complex.I * ((‖ξ‖ * u (p.1,p.2,unit ξ) : ℝ) : ℂ)) *
          radialPower 1 g ξ) * ((a (p.1,p.2,unit ξ) : ℂ) *
            ((angleDiff J u (p.1,p.2,unit ξ) X : ℝ) : ℂ)))
    rw [e₁,e₂,hw,hw]
    simp only [phaseExp,radialPower]
    ring

omit hn in
/-- `dA_a g = A_{da}g + iA_{a du}(λg)` for a smooth real amplitude and one moment. -/
theorem diff_phaseOperator {a : ℝ × M × Sphere → ℝ}
    (ha : SmoothParam (E × ChartPlane) J.carrier a) {g : Domain 3 → ℂ}
    (hg : Integrable (fun ξ => (1 + ‖ξ‖) ^ 1 • g ξ) volume) (hp : p.1 ∈ J.carrier) :
    Regular E J 1 (phaseOperator u (fun q => (a q : ℂ)) g) ∧
      diff (E := E) J (phaseOperator u (fun q => (a q : ℂ)) g) p =
        phaseOperator u (covectorAmplitude (E := E) J a) g p + Complex.I • phaseOperator u
          (fun q => (a q : ℂ) • covectorAmplitude (E := E) J u q) (radialPower 1 g) p := by
  have h := phaseIntegral_jet hu (param_complex ha) hg
  have hz := preferred_region (E := E) hp
  have hj := h.2 _ (chart_mem_maximalAtlas p.2) _ hz 1 le_rfl
  have h₁ := first_integral hz hj.1 hj.2
  have hφ := param_continuous hu hp
  have hg₀ : Integrable g volume := Strichartz.moment_zero hg
  have hg₁ : Integrable (radialPower 1 g) volume :=
    Strichartz.moment_zero (radialPower_moment (m := 0) (k := 1) (by simpa using hg))
  have i₁ := synthesis_integrable (V := ℝ × E →L[ℝ] ℂ)
    (a := fun θ => covectorAmplitude (E := E) J a (p.1,p.2,θ)) hφ
    (covectorAmplitude_continuous ha hp) hg₀
  have i₂ := synthesis_integrable (V := ℝ × E →L[ℝ] ℂ)
    (a := fun θ => (a (p.1,p.2,θ) : ℂ) • covectorAmplitude (E := E) J u (p.1,p.2,θ)) hφ
    (smul_continuous (V := ℝ × E →L[ℝ] ℂ) (c := fun θ => (a (p.1,p.2,θ) : ℂ))
      (a := fun θ => covectorAmplitude (E := E) J u (p.1,p.2,θ))
      (Complex.continuous_ofReal.comp (param_continuous ha hp))
      (covectorAmplitude_continuous hu hp)) hg₁
  rw [phaseOperator_scalar]
  refine ⟨h.1,?_⟩
  rw [← first_preferred _ hp,h₁.2]
  exact (integral_congr_ae (.of_forall fun ξ => diff_frequency hu ha g hp ξ)).trans
    (synthesis_combine i₁ i₂ Complex.I)

/-- **The classical half-wave with an absolute moment.** For `∫(1+λ)³|f| < ∞` the function `P[f]`
is `C³` up to the caps, `□P[f] = iA_c h` and `d□P[f] = iA_{dc}h - A_{c du}(λh)`, with `c = □u`
and `h = λf`. -/
theorem classical_moment (hf : Integrable (fun ξ => (1 + ‖ξ‖) ^ 3 • f ξ) volume) :
    Regular E J 3 (phaseOperator u (fun _ => (1:ℂ)) f) ∧ ∀ p : ℝ × M, p.1 ∈ J.carrier →
      box D (phaseOperator u (fun _ => (1:ℂ)) f) p =
          Complex.I * phaseOperator u (fun q => (boxAmplitude D u q : ℂ)) (radialPower 1 f) p ∧
        diff (E := E) J (box D (phaseOperator u (fun _ => (1:ℂ)) f)) p =
          Complex.I • phaseOperator u (covectorAmplitude (E := E) J (boxAmplitude D u))
              (radialPower 1 f) p -
            phaseOperator u (fun q => (boxAmplitude D u q : ℂ) • covectorAmplitude (E := E) J u q)
              (radialPower 1 (radialPower 1 f)) p := by
  rw [← halfWave_operator]
  have hf₂ : Integrable (fun ξ => (1 + ‖ξ‖) ^ 2 • f ξ) volume :=
    Restart.Completed.Annular.lower_moments hf 2 (by norm_num)
  have hh : Integrable (fun ξ => (1 + ‖ξ‖) ^ 1 • radialPower 1 f ξ) volume :=
    radialPower_moment (m := 1) (k := 1) hf₂
  refine ⟨halfWave_moment hu hf,fun p hp => ⟨box_halfWave D hu hn hf₂ hp,?_⟩⟩
  obtain ⟨hr,hd⟩ := diff_phaseOperator hu (boxAmplitude_param D hu) hh hp
  rw [diff_congr (fun q hq => box_halfWave D hu hn hf₂ hq) hp]
  have h := ((regular_differentiable hr hp).hasFDerivWithinAt.const_mul Complex.I).fderivWithin
    (side_unique J E _ ⟨hp,mem_univ _⟩)
  refine h.trans ?_
  change Complex.I • diff (E := E) J (phaseOperator u (fun q => (boxAmplitude D u q : ℂ))
    (radialPower 1 f)) p = _
  rw [hd,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,sub_eq_add_neg]

end Curvature.Aggregation.AssembledError
