import Curvature.Cartan.CurvatureSign.Vectors
import Curvature.Optical.HessianProjection.Frame
import Curvature.Optical.HessianProjection.Pair
import Curvature.Optical.HessianProjection.Second.TwoJets

/-!
# The frame for the second null adjoint

Lemma `st:p1-geometry:frame` for two arbitrary smooth functions `u, u'` with `Tu = |∇u| > 0` and
`Tu' = |∇u'| > 0` on one slab. These are exactly the optical null settings with the given clock.
The vector called `U` in the text is `Pair.T`. The connection is the spacetime one, the bracket is
that of the ambient manifold, and at the two caps all derivatives are the one-sided ones, which are
the limits from the interior by `smooth_commutator` and `smooth_transport`. The vacuum equation,
maximality and `S ≤ 1` are not needed.
-/

open Filter Module Set Manifold IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.HessianProjection.Second

open Coarea (NullSetting)

variable {E V₀ H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H₀} [ChartedSpace H₀ M] [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t u u' : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V₀ (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V₀) I g J t P j u) (h' : NullSetting (V := V₀) I g J t P j u')

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A smooth function with `Tu = |∇u| > 0` on a slab with smooth clock is an optical null setting,
so the results below hold for two arbitrary such functions. -/
theorem optical_functions [FiniteDimensional ℝ E]
    (slab : Coarea.TemporalSlab (V := V₀) I g J t P j) (ht : SmoothScalar I t)
    (hu : SmoothScalar I u) (ho : ∀ p, mvfderiv I u p (normal I g t p) =
      √(g p (Coarea.sliceGradient I g t u p) (Coarea.sliceGradient I g t u p)))
    (hpos : ∀ p, 0 < mvfderiv I u p (normal I g t p)) :
    ∃ h : NullSetting (V := V₀) I g J t P j u, h.Optical := by
  have hr (p : M) : Coarea.sliceGradient I g t u p ≠ 0 := fun h₀ => by
    have h := hpos p
    rw [ho,h₀,map_zero,Real.sqrt_zero] at h
    exact lt_irrefl _ h
  refine ⟨⟨slab,ht,hu,hr⟩,fun p => ?_⟩
  rw [NullSetting.b,inv_inv]
  exact ho p

/-- The projection `Π` of the ambient space to the screen, zero on `T` and `N`. -/
abbrev screenProj (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p := (jet h p).proj

/-- The spatial part `Z` of `[L',U]`, the formula of the lemma. Here `Π'` is the projection to the
second screen, `♯` is the metric dual and `ℓ = ∇ log n`. -/
def secondZ (p : M) : TangentSpace I p :=
  -((jet h p).d • Pair.T h h' p) + screenProj h' p (raise h p ((jet h p).chi (Pair.V h h' p))) -
    raise h' p ((jet h' p).chi (Pair.T h h' p)) - (jet h p).kappa (Pair.V h h' p) • Pair.T h h' p -
    Pair.q h h' p • screenProj h' p (raise h p (jet h p).zeta) -
    (Pair.q h h' p * (jet h p).k (h.N p) (h.N p)) • Pair.T h h' p +
    Pair.q h h' p • screenProj h' p (lapseGradient h p - raise h p ((jet h p).k (h'.N p)))

/-- The jets of two phases on one slab match. -/
theorem matched (p : M) : Matched (jet h p) (jet h' p) := ⟨rfl,rfl,rfl,rfl⟩

/-- `q = -|N-N'|²/2`, negative where the normals differ. -/
theorem pair_negative (p : M) :
    Pair.q h h' p = -(1/2) * g p (h.N p - h'.N p) (h.N p - h'.N p) ∧
      (h.N p ≠ h'.N p → Pair.q h h' p < 0) := by
  have h₁ := h.N_unit p
  have h₂ := h'.N_unit p
  have h₃ : g p (h'.N p) (h.N p) = Pair.s h h' p := h.metric.symm p _ _
  have h₄ : g p (h.N p) (h'.N p) = Pair.s h h' p := rfl
  have he : Pair.q h h' p = -(1/2) * g p (h.N p - h'.N p) (h.N p - h'.N p) := by
    simp only [Pair.q,map_sub,sub_apply,h₁,h₂,h₃,h₄]
    ring
  refine ⟨he,fun hN => ?_⟩
  have hp := h.spatial_positive (p := p) (u := h.N p - h'.N p)
    (by rw [map_sub,h.N_tangent,h'.N_tangent,sub_zero]) (sub_ne_zero.mpr hN)
  rw [he]
  linarith

/-- The differential of `q = g(L,L')`. -/
theorem q_deriv (p : M) (X : TangentSpace I p) : mvfderiv I (Pair.q h h') p X =
    g p (h.der h.L p X) (h'.L p) + g p (h.L p) (h'.der h'.L p X) := by
  have hd := h.metric.toSmoothMetric.pair_deriv h.smooth_L h'.smooth_L p X
  have he : (fun r => g r (h.L r) (h'.L r)) = Pair.q h h' := funext fun r => by
    have h₁ := h.T_unit r
    have h₂ : g r (h.N r) (h.T r) = 0 := (h.metric.symm r _ _).trans (h.N_perp r)
    have h₃ : g r (h.T r) (h'.N r) = 0 := h'.N_perp r
    change g r (h.T r + h.N r) (h.T r + h'.N r) = g r (h.N r) (h'.N r) - 1
    simp only [map_add,add_apply,h₁,h₂,h₃]
    ring
  rw [he] at hd
  exact hd

/-- The covariant derivative of `U = L-L'-qN'`. -/
theorem U_deriv (p : M) (X : TangentSpace I p) : h.der (Pair.T h h') p X =
    h.der h.L p X - h'.der h'.L p X - (mvfderiv I (Pair.q h h') p X • h'.N p +
      Pair.q h h' p • (h'.der h'.L p X - h'.der h'.T p X)) := by
  have hg := h.metric.toSmoothMetric
  have hU := Pair.T_smooth h h'
  have hN := Coarea.smooth_smul_field (Pair.q_smooth h h') h'.smooth_N
  have he : h.L = (Pair.T h h' + h'.L) + Pair.q h h' • h'.N := funext fun r => by
    change h.T r + h.N r = (h.N r - Pair.s h h' r • h'.N r + (h.T r + h'.N r)) +
      (Pair.s h h' r - 1) • h'.N r
    module
  have h₁ := Current.tangent_add hg
    (field_differentiable (Coarea.smooth_add_field hU h'.smooth_L) p) (field_differentiable hN p) X
  have h₂ := Current.tangent_add hg (field_differentiable hU p)
    (field_differentiable h'.smooth_L p) X
  have h₃ := Coarea.connection_smul hg (Pair.q_smooth h h') h'.smooth_N p X
  have h₄ := derivative_normal h' p X
  have h₅ : h.der h.L p X = h.der (Pair.T h h') p X + h'.der h'.L p X +
      (mvfderiv I (Pair.q h h') p X • h'.N p +
        Pair.q h h' p • (h'.der h'.L p X - h'.der h'.T p X)) := by
    rw [← h₄]
    refine (congrArg (fun Y => h.der Y p X) he).trans (h₁.trans ?_)
    exact congrArg₂ (· + ·) h₂ h₃
  rw [h₅]
  abel

/-- By vanishing torsion the commutator is the combination of the two jets. -/
theorem commutator_jets (p : M) :
    mlieBracket I h'.L (Pair.T h h') p = pairBracket (jet h p) (jet h' p) := by
  have ht := Cartan.torsion h.metric.toSmoothMetric h'.L (Pair.T h h') p
  have hU := U_deriv h h' p (h'.L p)
  rw [q_deriv] at hU
  rw [← ht]
  exact congrArg (fun Y => Y - h'.der h'.L p (Pair.T h h' p)) hU

/-- The commutator is smooth up to the caps, so its values there are limits from the interior. -/
theorem smooth_commutator (hatlas : HasChartExtensions I I (id : M → M)) :
    SmoothField I (mlieBracket I h'.L (Pair.T h h')) := by
  have hg := h.metric.toSmoothMetric
  have h₁ := hg.smooth_vectorDerivative hatlas h'.smooth_L (Pair.T_smooth h h')
  have h₂ := hg.smooth_vectorDerivative hatlas (Pair.T_smooth h h') h'.smooth_L
  have he : mlieBracket I h'.L (Pair.T h h') =
      (fun p => hg.vectorDerivative (Pair.T h h') p (h'.L p)) +
        (-fun _ => (1:ℝ)) • fun p => hg.vectorDerivative h'.L p (Pair.T h h' p) :=
    funext fun p => by
      rw [← Cartan.torsion hg,Pi.add_apply,Pi.smul_apply',Pi.neg_apply,neg_smul,one_smul,
        ← sub_eq_add_neg]
      rfl
  rw [he]
  exact Coarea.smooth_add_field h₁
    (Coarea.smooth_smul_field (Coarea.smooth_neg_scalar (SmoothScalar.constant 1)) h₂)

/-- `L'q` is smooth up to the caps. -/
theorem smooth_transport : SmoothScalar I fun p => mvfderiv I (Pair.q h h') p (h'.L p) :=
  Coarea.smooth_directional h.metric.toSmoothMetric (Pair.q_smooth h h') h'.smooth_L

/-- `Z` is the vector of the two jets. -/
theorem secondZ_jets (ho : h.Optical) (p : M) :
    secondZ h h' p = pairZ (jet h p) (jet h' p) := by
  have ht : (jet h p).DT (jet h p).T = lapseGradient h p := (frame_rules h ho p).time_time
  rw [pairZ,ht]
  rfl

variable (ho : h.Optical) (ho' : h'.Optical)
include ho ho'

/-- The commutator, the screen of `Z` and the derivative of `q`, at every point of the slab. -/
theorem second_frame_everywhere (p : M) :
    mlieBracket I h'.L (Pair.T h h') p =
      g p (lapseGradient h p) (Pair.T h h' p) • h'.L p + secondZ h h' p ∧
    (mvfderiv I t p (secondZ h h' p) = 0 ∧ g p (secondZ h h' p) (h'.N p) = 0) ∧
    mvfderiv I (Pair.q h h') p (h'.L p) =
      -((jet h p).d + (jet h p).kappa (Pair.V h h' p) +
        Pair.q h h' p * (jet h p).k (h.N p) (h.N p) + (jet h' p).d) * Pair.q h h' p +
        (jet h p).chi (Pair.V h h' p) (Pair.V h h' p) -
        Pair.q h h' p * (jet h p).zeta (Pair.V h h' p) := by
  have hb := pair_bracket (W := E) (jet_laws h ho p) (jet_laws h' ho' p) (matched h h' p)
  have hs := pairZ_screen (W := E) (jet_laws h ho p) (jet_laws h' ho' p) (matched h h' p)
  have hd := pair_transport (W := E) (jet_laws h ho p) (jet_laws h' ho' p) (matched h h' p)
  rw [commutator_jets,secondZ_jets h h' ho,lapse_pair h p (Pair.spatial h h' p).1,q_deriv]
  exact ⟨hb,⟨(h.T_perp_iff p _).mp ((h.metric.symm p _ _).trans hs.2.1),hs.2.2⟩,hd⟩

/-- **Lemma `st:p1-geometry:frame`.** Where the normals differ, `q < 0`, the commutator is
`[L',U] = g(ℓ,U)L'+Z` with the spatial vector `Z ∈ (N')^⊥`, and `L'q/q` has the stated value. -/
theorem second_frame (p : M) (hN : h.N p ≠ h'.N p) :
    Pair.q h h' p < 0 ∧
    mlieBracket I h'.L (Pair.T h h') p =
      g p (lapseGradient h p) (Pair.T h h' p) • h'.L p + secondZ h h' p ∧
    (mvfderiv I t p (secondZ h h' p) = 0 ∧ g p (secondZ h h' p) (h'.N p) = 0) ∧
    mvfderiv I (Pair.q h h') p (h'.L p) / Pair.q h h' p =
      -(jet h p).d - (jet h' p).d +
        (jet h p).chi (Pair.V h h' p) (Pair.V h h' p) / Pair.q h h' p -
        ((jet h p).zeta (Pair.V h h' p) + (jet h p).kappa (Pair.V h h' p)) -
        Pair.q h h' p * (jet h p).k (h.N p) (h.N p) := by
  have hq := (pair_negative h h' p).2 hN
  obtain ⟨h₁,h₂,h₃⟩ := second_frame_everywhere h h' ho ho' p
  refine ⟨hq,h₁,h₂,?_⟩
  have h₀ := hq.ne
  rw [h₃]
  field_simp
  ring

end Curvature.Optical.HessianProjection.Second
