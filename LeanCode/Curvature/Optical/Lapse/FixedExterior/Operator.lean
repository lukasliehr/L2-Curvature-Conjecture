import Curvature.Optical.Lapse.FixedExterior.Fields
import Curvature.Initial.Differentiate.Basic
import Curvature.Optical.PhaseSlab.Norms

/-!
# The operator with the symbol `q □u β^m N^{⊗r}`

Input for `st:lapse:fixed-exterior:bound`. The tensor `N^{⊗r}` is represented by the covariant
tensor `v ↦ ∏ g(N,v_i)`, whose observer length is the Hermitian length of `N^{⊗r}`. The operator is
an absolutely convergent integral over the frequencies, with integrand zero at `ξ = 0`. In the
exterior chart every component is the integral of the spatial-derivative estimate, and the squared
length is the sum of the squared moduli of the components in the frame `(T,e_1,e_2,e_3)`.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open AngularGeometry
open AngularGeometry.NormalSlab hiding region volume
open SlabCalculus hiding first
open Angular (Space Sphere)
open Atlas (differential)
open Buffer (coefMatrix)
open Chart (Form Lin)
open ClosedData (coords)
open Initial.Coercivity (radial)
open Initial.Continuity (frame)
open Initial.Differentiate (unit unit_apply unit_measurable)
open Observer (OrthoFrame)
open PhaseSlab (observer size size_sq adapted_frame)

theorem unit_eq (ξ : Space) : unit ξ = radial ξ := by
  by_cases h : ξ = 0
  · refine Subtype.ext ?_
    rw [unit,radial,dif_pos h]
    exact if_pos h
  · refine Subtype.ext ?_
    rw [unit_apply h,radial,dif_neg h]

section Synthesis
variable {V W Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] [MeasurableSpace Y]

open Classical in
/-- The frequency integrand `e^{i|ξ|φ(ξ/|ξ|)} a(ξ/|ξ|) h(ξ)`, with the value zero at `ξ = 0`. -/
def integrand (φ : Sphere → ℝ) (a : Sphere → V) (h : Space → ℂ) (ξ : Space) : V :=
  if ξ = 0 then 0 else
    (Complex.exp (Complex.I * ↑(‖ξ‖ * φ (unit ξ))) * h ξ) • a (unit ξ)

/-- The synthesis at one point, `∫ e^{i|ξ|φ(ξ/|ξ|)} a(ξ/|ξ|) h(ξ) dξ`. -/
def synthesis (φ : Sphere → ℝ) (a : Sphere → V) (h : Space → ℂ) : V := ∫ ξ, integrand φ a h ξ

variable {φ : Sphere → ℝ} {a : Sphere → V} {h h' : Space → ℂ}

theorem integrand_norm (φ : Sphere → ℝ) (a : Sphere → V) (h : Space → ℂ) (ξ : Space) :
    ‖integrand φ a h ξ‖ ≤ ‖a (unit ξ)‖ * ‖h ξ‖ := by
  rw [integrand]
  split_ifs
  · rw [norm_zero]
    positivity
  · rw [norm_smul,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul,mul_comm]

theorem integrand_map (T : V →L[ℂ] W) (ξ : Space) :
    T (integrand φ a h ξ) = integrand φ (fun θ => T (a θ)) h ξ := by
  rw [integrand,integrand]
  split_ifs
  · exact map_zero T
  · exact map_smul T _ _

/-- The integrand is a Borel function of a parameter and the frequency. -/
theorem integrand_borel {φ : Y → Sphere → ℝ} {a : Y → Sphere → V}
    (hφ : Measurable fun z : Y × Sphere => φ z.1 z.2)
    (ha : StronglyMeasurable fun z : Y × Sphere => a z.1 z.2) (hh : Measurable h) :
    StronglyMeasurable fun z : Y × Space => integrand (φ z.1) (a z.1) h z.2 := by
  have h0 : Measurable fun z : Y × Space => (z.1,unit z.2) :=
    measurable_fst.prodMk (unit_measurable.comp measurable_snd)
  have h1 : Measurable fun z : Y × Space =>
      Complex.exp (Complex.I * ↑(‖z.2‖ * φ z.1 (unit z.2))) * h z.2 :=
    (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_snd.norm.mul (hφ.comp h0))))).mul (hh.comp measurable_snd)
  classical
  exact StronglyMeasurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    stronglyMeasurable_const (h1.stronglyMeasurable.smul (ha.comp_measurable h0))

/-- The synthesis is a Borel function of a parameter. -/
theorem synthesis_borel {φ : Y → Sphere → ℝ} {a : Y → Sphere → V}
    (hφ : Measurable fun z : Y × Sphere => φ z.1 z.2)
    (ha : StronglyMeasurable fun z : Y × Sphere => a z.1 z.2) (hh : Measurable h) :
    StronglyMeasurable fun y => synthesis (φ y) (a y) h :=
  (integrand_borel hφ ha hh).integral_prod_right

/-- Absolute convergence for a bounded amplitude and an integrable datum. -/
theorem integrand_integrable (hφ : Measurable φ) (ha : StronglyMeasurable a) (hh : Measurable h)
    (hi : Integrable h) {C : ℝ} (hC : ∀ θ, ‖a θ‖ ≤ C) : Integrable (integrand φ a h) := by
  have h1 : StronglyMeasurable (integrand φ a h) :=
    (integrand_borel (Y := Unit) (φ := fun _ => φ) (a := fun _ => a) (hφ.comp measurable_snd)
      (ha.comp_measurable measurable_snd) hh).comp_measurable
      (measurable_const (a := ()) |>.prodMk measurable_id)
  refine (hi.norm.const_mul C).mono' h1.aestronglyMeasurable (.of_forall fun ξ => ?_)
  exact (integrand_norm φ a h ξ).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

theorem synthesis_map [CompleteSpace V] [CompleteSpace W] (hi : Integrable (integrand φ a h))
    (T : V →L[ℂ] W) : T (synthesis φ a h) = synthesis φ (fun θ => T (a θ)) h := by
  rw [synthesis,synthesis,← T.integral_comp_comm hi]
  exact integral_congr_ae (.of_forall fun ξ => integrand_map T ξ)

/-- The synthesis depends only on the class of the datum. -/
theorem synthesis_congr (φ : Sphere → ℝ) (a : Sphere → V) (hh : h =ᵐ[volume] h') :
    synthesis φ a h = synthesis φ a h' :=
  integral_congr_ae (hh.mono fun ξ hξ => by simp only [integrand,hξ])

end Synthesis

section Tensor
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The evaluation of a complex tensor. -/
def evaluate {r : ℕ} (v : Fin r → G) : (G [×r]→L[ℝ] ℂ) →L[ℂ] ℂ where
  toFun T := T v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => G) ℂ v).continuous

/-- The complex covariant tensor `α^{⊗r}`. -/
def power (r : ℕ) (α : G →L[ℝ] ℝ) : G [×r]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousMultilinearMap
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap fun _ => α)

theorem power_apply {r : ℕ} (α : G →L[ℝ] ℝ) (v : Fin r → G) :
    power r α v = ((∏ i, α (v i) : ℝ) : ℂ) := rfl

theorem power_continuous (r : ℕ) : Continuous (power (G := G) r) := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin r => G) (fun _ : Fin r => ℝ) ℝ
  have h : Continuous fun α : G →L[ℝ] ℝ => fun _ : Fin r => α :=
    continuous_pi fun _ => continuous_id
  have h1 : Continuous fun α : G →L[ℝ] ℝ =>
      (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap fun _ => α :=
    (L.cont.comp h).clm_apply continuous_const
  exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r => G) ℝ ℂ
    Complex.ofRealCLM).continuous.comp h1

end Tensor

section Definitions
variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] (D : NormalSlab J Space M)
    (χ : OpenPartialHomeomorph M Space) (u : ℝ × M × Sphere → ℝ)

/-- The scalar factor `q □u β^m` with `β = b - 1`. -/
def scalarSymbol (q : M → ℂ) (m : ℕ) (p : ℝ × M) (θ : Sphere) : ℂ :=
  q p.2 * ((box D (atAngle u θ) p : ℝ) : ℂ) * (((opticalLapse D u p θ - 1)^m : ℝ) : ℂ)

/-- The symbol `q □u β^m N^{⊗r}`. -/
def symbol (q : M → ℂ) (m r : ℕ) (p : ℝ × M) (θ : Sphere) : (ℝ × Space) [×r]→L[ℝ] ℂ :=
  scalarSymbol D u q m p θ • power r (D.metric p (opticalNormal D u p θ))

/-- The operator `A_{q □u β^m N^{⊗r}}`. -/
def operator (q : M → ℂ) (m r : ℕ) (h : Space → ℂ) (p : ℝ × M) : (ℝ × Space) [×r]→L[ℝ] ℂ :=
  synthesis (fun θ => u (p.1,p.2,θ)) (symbol D u q m r p) h

/-- The covector `-b D_x u` of the normal in the chart. -/
def conormal (z : ℝ × Space) (θ : Sphere) : Space →L[ℝ] ℝ :=
  -(opticalLapse D u (base χ z) θ •
    (fderivWithin ℝ (fun y : ℝ × Space => u (y.1,χ.symm y.2,θ)) (region J χ) z).comp
      (.inr ℝ ℝ Space))

/-- The frame `(T,e_1,e_2,e_3)`. -/
def slabFrame (p : ℝ × M) : Fin 4 → ℝ × Space :=
  Fin.cons (D.T p) fun i => (0,exteriorFrame D χ p i)

/-- The components of `N^{⊗r}` in the frame `(T,e_1,e_2,e_3)`. -/
def weight (r : ℕ) (I : Fin r → Fin 4) (p : ℝ × M) (θ : Sphere) : ℝ :=
  ∏ k, (Fin.cons 0 (fun i => normalComponent D χ u i p θ) : Fin 4 → ℝ) (I k)

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem symbol_component (q : M → ℂ) (m : ℕ) {r : ℕ} (I : Fin r → Fin 4) (p : ℝ × M) (θ : Sphere) :
    symbol D u q m r p θ (fun k => slabFrame D χ p (I k)) =
      scalarSymbol D u q m p θ * (weight D χ u r I p θ : ℂ) := by
  have h (i : Fin 4) : D.metric p (opticalNormal D u p θ) (slabFrame D χ p i) =
      (Fin.cons 0 (fun i => normalComponent D χ u i p θ) : Fin 4 → ℝ) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [D.metric_apply]
      change -(D.n p)^2 * 0 * _ + D.h p.1 p.2 _ 0 = 0
      rw [mul_zero,zero_mul,zero_add]
      exact map_zero _
    · rw [D.metric_apply]
      change -(D.n p)^2 * 0 * 0 + _ = _
      rw [mul_zero,zero_add]
      rfl
  change scalarSymbol D u q m p θ • power r _ _ = _
  rw [power_apply,smul_eq_mul,weight]
  simp only [h]

end Definitions

namespace ExteriorPhase
variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] {D : NormalSlab J Space M}
    {χ : OpenPartialHomeomorph M Space} {u : ℝ × M × Sphere → ℝ} {R₀ : ℝ} {z : ℝ × Space}
    {p : ℝ × M} {θ : Sphere} {r : ℕ} (P : ExteriorPhase D χ u R₀)
include P

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem conormal_joint : JointOn (region J χ) fun z : (ℝ × Space) × Sphere =>
    conormal D χ u z.1 z.2 := by
  let A : (ℝ × Space →L[ℝ] ℝ) →L[ℝ] (Space →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ Space)
  have hA : ContDiff ℝ ∞ fun q : ℝ × Space →L[ℝ] ℝ => A q :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ × Space →L[ℝ] ℝ) (F := Space →L[ℝ] ℝ) A
  have h : JointOn (region J χ) fun z : (ℝ × Space) × Sphere =>
      (opticalLapse D u (base χ z.1) z.2,
        A (fderivWithin ℝ (fun y : ℝ × Space => u (y.1,χ.symm y.2,z.2)) (region J χ) z.1)) :=
    P.lapse_joint.pair (P.slope.post hA)
  exact h.post (φ := fun w : ℝ × (Space →L[ℝ] ℝ) => -(w.1 • w.2))
    (contDiff_fst.smul contDiff_snd).neg

/-- The pairing with the normal in the chart. -/
theorem metric_normal (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (θ : Sphere)
    (X : ℝ × Space) : D.metric p (opticalNormal D u p θ) X =
      conormal D χ u (coords χ p) θ (differential P.chart hx X.2) := by
  have hz := coords_region hp hx
  have h1 := P.grad_eq hz θ (differential P.chart hx X.2)
  have h (B : Form Space) (b : ℝ) (v w : Space) : B (-(b • v)) w = -(b * B v w) := by
    rw [map_neg,map_smul]
    rfl
  obtain ⟨t,x⟩ := p
  have hc : χ.symm (χ x) = x := χ.left_inv hx
  have h2 : (differential P.chart (χ.map_target hz.2)).symm (differential P.chart hx X.2) =
      X.2 := by
    have h3 : ∀ {y : M} (hy : y ∈ χ.source) (_ : y = x),
        (differential P.chart hy).symm (differential P.chart hx X.2) = X.2 := by
      intro y hy he
      subst he
      exact (differential P.chart hx).symm_apply_apply _
    exact h3 _ hc
  rw [h2] at h1
  have h4 : base χ (coords χ (t,x)) = (t,x) := base_coords hx
  rw [h4] at h1
  rw [D.metric_apply]
  change -(D.n (t,x))^2 * 0 * X.1 + D.h t x (-(opticalLapse D u (t,x) θ •
    D.grad (t,x) (atAngle u θ))) X.2 = -(opticalLapse D u (base χ (coords χ (t,x))) θ *
      fderivWithin ℝ (fun y : ℝ × Space => u (y.1,χ.symm y.2,θ)) (region J χ) (coords χ (t,x))
        (0,differential P.chart hx X.2))
  rw [h4,← h1,mul_zero,zero_mul,zero_add]
  refine (h (D.h t x) _ _ _).trans ?_
  change _ = -(_ * D.h t (χ.symm (χ x)) (D.grad (t,x) (atAngle u θ)) X.2)
  rw [hc]
  rfl

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
/-- The slab frame is orthonormal for the observer metric. -/
theorem frame_orthonormal (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) :
    ∃ b : Basis (Fin 4) ℝ (ℝ × Space), OrthoFrame (observer D p).toBilinForm b ∧
      ∀ i, b i = slabFrame D χ p i := by
  have hz := coords_region hp hx
  obtain ⟨b,hb,he⟩ := Exterior.LapseEquation.frame_basis (gram_definite P.chart hz)
  let c : Basis (Fin 3) ℝ Space := b.map (differential P.chart hx).symm.toLinearEquiv
  have hc (i) : c i = exteriorFrame D χ p i := by
    change (differential P.chart hx).symm (b i) = _
    rw [he i]
    rfl
  have ho : OrthoFrame (D.slice p).toBilinForm c := fun i j => by
    rw [← hb i j]
    change D.h p.1 p.2 ((differential P.chart hx).symm (b i))
      ((differential P.chart hx).symm (b j)) =
        RicciCoordinates.form (coefMatrix (D.spatialIn χ (coords χ p))) (b i) (b j)
    rw [show RicciCoordinates.form (coefMatrix (D.spatialIn χ (coords χ p))) =
      D.spatialIn χ (coords χ p) from Buffer.form_coef _]
    exact (Atlas.coefficients_apply P.chart hx (D.h p.1) (b i) (b j)).symm
  obtain ⟨a,ha,hs,hao⟩ := adapted_frame D hp ho
  refine ⟨a,hao,fun i => ?_⟩
  refine Fin.cases ha (fun j => ?_) i
  rw [hs j,hc j]
  rfl

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem size_components (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source)
    (F : (ℝ × Space) [×r]→L[ℝ] ℂ) :
    size D p F ^ 2 = ∑ I : Fin r → Fin 4, ‖F fun k => slabFrame D χ p (I k)‖ ^ 2 := by
  obtain ⟨b,hb,he⟩ := P.frame_orthonormal hp hx
  rw [size_sq D hp hb]
  simp only [he]

end ExteriorPhase

end Curvature.Optical.Lapse.FixedExterior
