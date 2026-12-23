import Curvature.Connection.Setting.Scalar
import Curvature.Optical.HessianProjection.Divergence
import Curvature.Optical.HessianProjection.OnePhase

/-!
# An ordered pair of optical phases

Definition `st:A-exact:notation`, the fields of an ordered pair of phases on one slab. The second
phase carries the primed fields. In the text `sinSq = 1-s²` is called `h`. The combinations `T, V,
W` are smooth spatial fields, and the locus `{q ≠ 0, 1-s² > 0}` is relatively open. On it the three
divergence operators have differentiable coefficients, and the product rule gives their values.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.HessianProjection.Pair

open Coarea (NullSetting smooth_metric_scalar smooth_add_field smooth_smul_field)

variable {E V₀ H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H₀} [ChartedSpace H₀ M] [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t u u' : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V₀ (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V₀) I g J t P j u) (h' : NullSetting (V := V₀) I g J t P j u')

/-- `Φ = λu-λ'u'`. -/
def Φ (_ : NullSetting (V := V₀) I g J t P j u) (_ : NullSetting (V := V₀) I g J t P j u')
    (l l' : ℝ) (p : M) : ℝ := l * u p - l' * u' p

/-- `s = g(N,N')`. -/
def s (p : M) : ℝ := g p (h.N p) (h'.N p)

/-- `q = s-1`. -/
def q (p : M) : ℝ := s h h' p - 1

/-- `1-s²`, denoted by `h` in the text. -/
def sinSq (p : M) : ℝ := 1 - s h h' p ^ 2

/-- `T = N-sN'`. -/
def T (p : M) : TangentSpace I p := h.N p - s h h' p • h'.N p

/-- `V = N'-sN`. -/
def V (p : M) : TangentSpace I p := h'.N p - s h h' p • h.N p

/-- `W = N+N'`. -/
def W (p : M) : TangentSpace I p := h.N p + h'.N p

/-- The relatively open set `{q ≠ 0, 1-s² > 0}`. -/
def locus : Set M := {p | q h h' p ≠ 0 ∧ 0 < sinSq h h' p}

theorem s_smooth : SmoothScalar I (s h h') :=
  smooth_metric_scalar h.metric.toSmoothMetric h.smooth_N h'.smooth_N

theorem q_smooth : SmoothScalar I (q h h') := (s_smooth h h').sub (SmoothScalar.constant 1)

theorem sinSq_smooth : SmoothScalar I (sinSq h h') := by
  have hs := (SmoothScalar.constant (I := I) (M := M) 1).sub ((s_smooth h h').mul (s_smooth h h'))
  have he : sinSq h h' = fun p => 1 - s h h' p * s h h' p := funext fun p => by rw [sinSq,pow_two]
  rw [he]
  exact hs

theorem combination_smooth {Y Z : ∀ p : M, TangentSpace I p} (hY : SmoothField I Y)
    (hZ : SmoothField I Z) : SmoothField I fun p => Y p - s h h' p • Z p := by
  have he : (fun p => Y p - s h h' p • Z p) = Y + (-s h h') • Z := funext fun p => by
    rw [Pi.add_apply,Pi.smul_apply',Pi.neg_apply,neg_smul,sub_eq_add_neg]
  rw [he]
  exact smooth_add_field hY (smooth_smul_field (Coarea.smooth_neg_scalar (s_smooth h h')) hZ)

theorem T_smooth : SmoothField I (T h h') := combination_smooth h h' h.smooth_N h'.smooth_N
theorem V_smooth : SmoothField I (V h h') := combination_smooth h h' h'.smooth_N h.smooth_N
theorem W_smooth : SmoothField I (W h h') := smooth_add_field h.smooth_N h'.smooth_N

/-- The three combinations are tangent to the slices. -/
theorem spatial (p : M) : mvfderiv I t p (T h h' p) = 0 ∧ mvfderiv I t p (V h h' p) = 0 ∧
    mvfderiv I t p (W h h' p) = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [T,map_sub,map_smul,h.N_tangent,h'.N_tangent,smul_zero,sub_zero]
  · rw [V,map_sub,map_smul,h.N_tangent,h'.N_tangent,smul_zero,sub_zero]
  · rw [W,map_add,h.N_tangent,h'.N_tangent,add_zero]

/-- `T` is orthogonal to `N'`, `V` is orthogonal to `N`, and both have square `1-s²`. -/
theorem pairings (p : M) : g p (T h h' p) (h'.N p) = 0 ∧ g p (V h h' p) (h.N p) = 0 ∧
    g p (T h h' p) (T h h' p) = sinSq h h' p ∧ g p (V h h' p) (V h h' p) = sinSq h h' p := by
  have h₁ := h.N_unit p
  have h₂ := h'.N_unit p
  have h₃ : g p (h'.N p) (h.N p) = s h h' p := h.metric.symm p _ _
  have h₄ : g p (h.N p) (h'.N p) = s h h' p := rfl
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [T,V,sinSq,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,h₁,h₂,h₃,h₄] <;> ring

theorem isOpen_locus : IsOpen (locus h h') := by
  have hc : Continuous (s h h') := (Coarea.scalar_contMDiff (s_smooth h h')).continuous
  exact ((hc.sub continuous_const).isOpen_preimage _ isOpen_compl_singleton).inter
    (isOpen_lt continuous_const (continuous_const.sub (hc.pow 2)))

omit [IsManifold I ∞ M] in
/-- `1-s² > 0` alone gives `q ≠ 0`. -/
theorem q_ne {p : M} (hp : 0 < sinSq h h' p) : q h h' p ≠ 0 := by
  intro hq
  have hs : s h h' p = 1 := sub_eq_zero.mp hq
  rw [sinSq,hs] at hp
  norm_num at hp

/-- A complex scalar times a quotient of smooth functions. -/
def coefficient (a c : M → ℝ) (H : M → ℂ) (p : M) : ℂ := a p * H p / c p

omit [FiniteDimensional ℝ E] in
theorem coefficient_differentiable {a c : M → ℝ} (ha : SmoothScalar I a) (hc : SmoothScalar I c)
    {H : M → ℂ} {p : M} (hH : MDifferentiableAt I 𝓘(ℝ,ℂ) H p) (h₀ : c p ≠ 0) :
    MDifferentiableAt I 𝓘(ℝ,ℂ) (coefficient a c H) p := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h₁ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun r => a r * (c r)⁻¹) p :=
    (ha.mdifferentiable p).mul
      (((hasDerivAt_inv h₀).differentiableAt.mdifferentiableAt).comp p (hc.mdifferentiable p))
  have h₂ : MDifferentiableAt I 𝓘(ℝ,ℂ) (fun r => ((a r * (c r)⁻¹ : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.differentiableAt.mdifferentiableAt).comp p h₁
  have he : coefficient a c H = fun r => ((a r * (c r)⁻¹ : ℝ) : ℂ) * H r := funext fun r => by
    rw [coefficient]
    push_cast
    ring
  rw [he]
  exact h₂.mul hH

/-- `𝓑_L H = (i/λ') Div₄((b'H/q)L)`. -/
def opL (l' : ℝ) (H : M → ℂ) (p : M) : ℂ :=
  Complex.I / l' * scaledDivergence h.metric.toSmoothMetric (coefficient h'.b (q h h') H) h.L p

/-- `𝓑_T H = -(i/λ) Div₄((bH/(1-s²))T)`. -/
def opT (l : ℝ) (H : M → ℂ) (p : M) : ℂ :=
  -(Complex.I / l) *
    scaledDivergence h.metric.toSmoothMetric (coefficient h.b (sinSq h h') H) (T h h') p

/-- `𝓑_V H = (i/λ') Div₄((b'H/(1-s²))V)`. -/
def opV (l' : ℝ) (H : M → ℂ) (p : M) : ℂ :=
  Complex.I / l' *
    scaledDivergence h.metric.toSmoothMetric (coefficient h'.b (sinSq h h') H) (V h h') p

/-- The values of the operators on the locus, by the product rule for the divergence. -/
theorem operators {p : M} (hp : p ∈ locus h h') {H : M → ℂ}
    (hH : MDifferentiableAt I 𝓘(ℝ,ℂ) H p) (l l' : ℝ) :
    opL h h' l' H p = Complex.I / l' * (coefficient h'.b (q h h') H p *
      (Current.divergence h.metric.toSmoothMetric h.L p : ℂ) +
        mvfderiv I (coefficient h'.b (q h h') H) p (h.L p)) ∧
    opT h h' l H p = -(Complex.I / l) * (coefficient h.b (sinSq h h') H p *
      (Current.divergence h.metric.toSmoothMetric (T h h') p : ℂ) +
        mvfderiv I (coefficient h.b (sinSq h h') H) p (T h h' p)) ∧
    opV h h' l' H p = Complex.I / l' * (coefficient h'.b (sinSq h h') H p *
      (Current.divergence h.metric.toSmoothMetric (V h h') p : ℂ) +
        mvfderiv I (coefficient h'.b (sinSq h h') H) p (V h h' p)) := by
  have hq := coefficient_differentiable h'.smooth_b (q_smooth h h') hH hp.1
  have hT := coefficient_differentiable h.smooth_b (sinSq_smooth h h') hH hp.2.ne'
  have hV := coefficient_differentiable h'.smooth_b (sinSq_smooth h h') hH hp.2.ne'
  exact ⟨congrArg _ (scaledDivergence_apply _ hq (field_differentiable h.smooth_L p)),
    congrArg _ (scaledDivergence_apply _ hT (field_differentiable (T_smooth h h') p)),
    congrArg _ (scaledDivergence_apply _ hV (field_differentiable (V_smooth h h') p))⟩

end Curvature.Optical.HessianProjection.Pair
