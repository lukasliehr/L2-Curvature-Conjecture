import Curvature.Aggregation.OrientedGram.Commutator
import Curvature.Aggregation.OrientedGram.FirstCurrent
import Curvature.Optical.HessianProjection.Frame

/-!
# The pointwise currents for the two null adjoints

Lemma `st:fm143-2:null-currents`. For two positively normalized phases of one temporal slab with
`q ≠ 0`, `λ, λ' > 0`, `F ∈ C¹` and `G ∈ C²` up to the caps, put `C = 1/(λλ'q²)`,
`J₁ = -c₊FG L`, `J₂ = -CF U(G) L'`, `H₁ = aa'FG`, `H₂ = c₊F U(G)`, `R₁ = c₊FG`, `R₂ = CF U(G)`.
Both currents are C¹ up to the caps, `i dΦ(J_j) = H_j`, `n dt(J_j) = -R_j`, and `B_j = -Div J_j` are
the stated densities, with the Lie bracket `[L',U]` of the ambient manifold.
-/

open Filter Module Set Manifold IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Coarea (NullSetting IsC1Map IsC1Field complexPart)
open Optical.HessianProjection (field_differentiable complexDivergence scaledDivergence
  scaledDivergence_apply jet frame_rules)
open Optical.HessianProjection.Pair (Φ q_smooth T_smooth)

section Pointwise

variable {E V₀ H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H₀} [ChartedSpace H₀ M] [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t u u' : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V₀ (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V₀) I g J t P j u) (h' : NullSetting (V := V₀) I g J t P j u')

local notation "q" => Optical.HessianProjection.Pair.q h h'
local notation "U" => Optical.HessianProjection.Pair.T h h'
local notation "V" => Optical.HessianProjection.Pair.V h h'

/-- The coefficient `C = 1/(λλ'q²)`. -/
def cPair (l l' : ℝ) (p : M) : ℂ := (((l * l' * q p ^ 2)⁻¹ : ℝ) : ℂ)

variable {p : M}

/-- `dC = -2C dq/q`. -/
theorem cPair_deriv {l l' : ℝ} (hl : l ≠ 0) (hl' : l' ≠ 0) (hq : q p ≠ 0) :
    MDifferentiableAt I 𝓘(ℝ,ℂ) (cPair h h' l l') p ∧ ∀ v : TangentSpace I p,
      mvfderiv I (cPair h h' l l') p v =
        -(cPair h h' l l' p * ((2 * mvfderiv I q p v / q p : ℝ) : ℂ)) := by
  have dq := (q_smooth h h').mdifferentiable p
  have hφ : HasDerivAt (fun x : ℝ => (((l * l' * x ^ 2)⁻¹ : ℝ) : ℂ))
      ((-(l * l' * (2 * q p)) / (l * l' * q p ^ 2) ^ 2 : ℝ) : ℂ) (q p) := by
    have h₀ : l * l' * q p ^ 2 ≠ 0 := by positivity
    have h₁ : HasDerivAt (fun x : ℝ => l * l' * x ^ 2) (l * l' * (2 * q p)) (q p) := by
      simpa using (hasDerivAt_pow 2 (q p)).const_mul (l * l')
    exact (h₁.fun_inv h₀).ofReal_comp
  obtain ⟨h₁,h₂⟩ := chain_deriv dq hφ
  refine ⟨h₁,fun v => (h₂ v).trans ?_⟩
  have k₁ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have k₂ : (l' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl'
  have k₃ : ((q p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  rw [Complex.real_smul,cPair]
  push_cast
  field_simp

variable {F G : M → ℂ}

/-- The function `U(G)` for the pair vector `U = N - sN'`. -/
def pairDerivative (G : M → ℂ) (p : M) : ℂ := mvfderiv I G p (U p)

/-- The density `R₂ = CF U(G)` of the second flux. -/
def secondFlux (l l' : ℝ) (F G : M → ℂ) (p : M) : ℂ :=
  cPair h h' l l' p * (F p * pairDerivative h h' G p)

/-- The current `J₂ = -CF U(G) L'`. -/
def secondCurrent (l l' : ℝ) (F G : M → ℂ) :
    (∀ p : M, TangentSpace I p) × (∀ p : M, TangentSpace I p) :=
  complexSection (fun p => -secondFlux h h' l l' F G p) h'.L

/-- The bulk density `B₂ = C((VF)U(G) + q(NF)U(G) + (LF)U(G) + F U(L'G) + F[L',U]G
+ (τ' - d' - 2L'q/q)F U(G))`. -/
def secondBulk (l l' : ℝ) (F G : M → ℂ) (p : M) : ℂ :=
  cPair h h' l l' p * (mvfderiv I F p (V p) * pairDerivative h h' G p +
    q p * mvfderiv I F p (h.N p) * pairDerivative h h' G p +
    mvfderiv I F p (h.L p) * pairDerivative h h' G p +
    F p * mvfderiv I (fun r => mvfderiv I G r (h'.L r)) p (U p) +
    F p * mvfderiv I G p (mlieBracket I h'.L U p) +
    ((h'.tau p - (jet h' p).d - 2 * mvfderiv I q p (h'.L p) / q p : ℝ) : ℂ) *
      (F p * pairDerivative h h' G p))

/-- The phase derivative of the second current, `i dΦ(J₂) = c₊F U(G)`. -/
theorem secondCurrent_phase (ho : h.Optical) (ho' : h'.Optical) {l l' : ℝ} (hl : l ≠ 0)
    (hl' : l' ≠ 0) (hq : q p ≠ 0) :
    Complex.I * complexDifferential (Φ h h' l l') (secondCurrent h h' l l' F G) p =
      cPlus h h' l' p * (F p * pairDerivative h h' G p) := by
  have h₀ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have h₁ : (l' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl'
  have h₂ : ((q p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  rw [secondCurrent,complexDifferential_section,(phase_generators h h' ho ho' l l' p).2,secondFlux,
    cPlus,cPair]
  push_cast
  field_simp

/-- `n dt(J₂) = -CF U(G)`. -/
theorem secondCurrent_flux (l l' : ℝ) :
    (h.n p : ℂ) * complexDifferential t (secondCurrent h h' l l' F G) p =
      -secondFlux h h' l l' F G p := by
  have hn : (h.n p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.n_pos p).ne'
  have hL : mvfderiv I t p (h'.L p) = (h.n p)⁻¹ := h'.L_time p
  rw [secondCurrent,complexDifferential_section,hL]
  push_cast
  field_simp

/-- The bulk density of the second current, `-Div J₂ = B₂`, at every point at which `F` is
differentiable and `G` has a local C² extension. -/
theorem secondCurrent_divergence (ho' : h'.Optical) {l l' : ℝ} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (hq : q p ≠ 0) (hF : MDifferentiableAt I 𝓘(ℝ,ℂ) F p) {K : E → ℂ} {W : Set E}
    (hG : JetRep I G p p K W) :
    -complexDivergence h.metric.toSmoothMetric (secondCurrent h h' l l' F G).1
      (secondCurrent h h' l l' F G).2 p = secondBulk h h' l l' F G p := by
  obtain ⟨dc,hc⟩ := cPair_deriv h h' hl hl' hq
  obtain ⟨dG₀,hG₁⟩ := bracket_along h'.smooth_L (T_smooth h h') hG
  have dG : MDifferentiableAt I 𝓘(ℝ,ℂ) (pairDerivative h h' G) p := dG₀
  have dFG : MDifferentiableAt I 𝓘(ℝ,ℂ) (fun r => F r * pairDerivative h h' G r) p := hF.mul dG
  have dz : MDifferentiableAt I 𝓘(ℝ,ℂ) (secondFlux h h' l l' F G) p := dc.mul dFG
  have dn : MDifferentiableAt I 𝓘(ℝ,ℂ) (fun r => -secondFlux h h' l l' F G r) p := dz.neg
  have hn (v : TangentSpace I p) : mvfderiv I (fun r => -secondFlux h h' l l' F G r) p v =
      -mvfderiv I (secondFlux h h' l l' F G) p v := by
    have h₀ : mvfderiv I (-secondFlux h h' l l' F G) p =
        -mvfderiv I (secondFlux h h' l l' F G) p := mvfderiv_neg
    exact DFunLike.congr_fun h₀ v
  have hz (v : TangentSpace I p) : mvfderiv I (secondFlux h h' l l' F G) p v =
      cPair h h' l l' p * (F p * mvfderiv I (pairDerivative h h' G) p v +
        pairDerivative h h' G p * mvfderiv I F p v) +
        F p * pairDerivative h h' G p * mvfderiv I (cPair h h' l l') p v := by
    rw [← product_deriv hF dG]
    exact product_deriv dc dFG v
  have hd : complexDivergence h.metric.toSmoothMetric (secondCurrent h h' l l' F G).1
      (secondCurrent h h' l l' F G).2 p =
        scaledDivergence h'.metric.toSmoothMetric (fun r => -secondFlux h h' l l' F G r) h'.L p :=
    rfl
  have hs : mvfderiv I F p (h'.L p) = mvfderiv I F p (h.L p) + mvfderiv I F p (V p) +
      q p * mvfderiv I F p (h.N p) := by
    rw [(generator_split h h' p).2,map_add,map_add,map_smul,Complex.real_smul]
  have hg : mvfderiv I (pairDerivative h h' G) p (h'.L p) =
      mvfderiv I (fun r => mvfderiv I G r (h'.L r)) p (U p) +
        mvfderiv I G p (mlieBracket I h'.L U p) := hG₁
  rw [hd,scaledDivergence_apply _ dn (field_differentiable h'.smooth_L p),
    generator_divergence h' ho',(frame_rules h' ho' p).generator_log,hn,hz,hc,hs,hg,secondFlux,
    secondBulk]
  push_cast
  ring

end Pointwise

/-! ### Regularity up to the caps -/

section Regularity

variable {E V₀ H₀ M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H₀} [ChartedSpace H₀ M] [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t u u' : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V₀ (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V₀) I g J t P j u) (h' : NullSetting (V := V₀) I g J t P j u')

/-- The coefficient `C` is C¹ up to the caps when `q` has no zero. -/
theorem cPair_c1 {l l' : ℝ} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (hq : ∀ p, Optical.HessianProjection.Pair.q h h' p ≠ 0) : IsC1Map I (cPair h h' l l') := by
  refine c1_comp (φ := fun x : ℝ => (((l * l' * x ^ 2)⁻¹ : ℝ) : ℂ)) (q_smooth h h').map
    (isOpen_compl_singleton (x := (0 : ℝ))) ?_ hq
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.inv (by fun_prop) fun x hx => ?_)
  have hx' : x ≠ 0 := hx
  positivity

/-- The four scalars attached to the two currents: the input `H_j`, the flux `R_j`, the current
`J_j` itself and the bulk density `B_j`. -/
structure CurrentRules (l l' : ℝ) (H R B : M → ℂ)
    (Y : (∀ p : M, TangentSpace I p) × (∀ p : M, TangentSpace I p)) : Prop where
  /-- The current is C¹ up to the caps. -/
  regular : IsC1Field I Y.1 ∧ IsC1Field I Y.2
  /-- `i dΦ(J_j) = H_j`. -/
  phase : ∀ p, Complex.I * complexDifferential (Φ h h' l l') Y p = H p
  /-- `n dt(J_j) = -R_j`. -/
  flux : ∀ p, (h.n p : ℂ) * complexDifferential t Y p = -R p
  /-- `B_j = -Div J_j`. -/
  bulk : ∀ p, B p = -complexDivergence h.metric.toSmoothMetric Y.1 Y.2 p

/-- Lemma `st:fm143-2:null-currents`: for `F ∈ C¹`, `G ∈ C²` up to the caps, `q ≠ 0` everywhere and
`λ, λ' > 0` the currents `J₁ = -c₊FG L` and `J₂ = -CF U(G) L'` are C¹ up to the caps, with
`i dΦ(J₁) = aa'FG`, `i dΦ(J₂) = c₊F U(G)`, `n dt(J₁) = -c₊FG`, `n dt(J₂) = -CF U(G)`, and `-Div J_j`
are the densities `B₁` and `B₂`. -/
theorem null_currents (ho : h.Optical) (ho' : h'.Optical)
    (hq : ∀ p, Optical.HessianProjection.Pair.q h h' p ≠ 0) {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l')
    {F G : M → ℂ} (hF : IsC1Map I F) (hG : IsC2Map I G) :
    CurrentRules h h' l l' (fun p => ((h.b p)⁻¹ : ℝ) * ((h'.b p)⁻¹ : ℝ) * (F p * G p))
      (fun p => cPlus h h' l' p * (F p * G p)) (firstBulk h h' l' F G)
      (firstCurrent h h' l' F G) ∧
    CurrentRules h h' l l'
      (fun p => cPlus h h' l' p *
        (F p * mvfderiv I G p (Optical.HessianProjection.Pair.T h h' p)))
      (fun p => cPair h h' l l' p *
        (F p * mvfderiv I G p (Optical.HessianProjection.Pair.T h h' p)))
      (secondBulk h h' l l' F G) (secondCurrent h h' l l' F G) := by
  obtain ⟨r₁,r₂,hp,hf,hb,-⟩ := first_current h h' ho ho' hq l hl' hF hG.c1
  have hz : IsC1Map I fun p => -secondFlux h h' l l' F G p :=
    ((cPair_c1 h h' hl.ne' hl'.ne' hq).mul (hF.mul (hG.along (T_smooth h h').c1))).linear
      (-ContinuousLinearMap.id ℝ ℂ)
  refine ⟨⟨⟨r₁,r₂⟩,hp,hf,fun p => (hb p).symm⟩,c1_scaled hz h'.smooth_L.c1,
    fun p => secondCurrent_phase h h' ho ho' hl.ne' hl'.ne' (hq p),
    fun p => secondCurrent_flux h h' l l',fun p => ?_⟩
  obtain ⟨K,W,D⟩ := hG p p (mem_extChartAt_source p)
  exact (secondCurrent_divergence h h' ho' hl.ne' hl'.ne' (hq p) (hF.differentiable p) D).symm

end Regularity

end Curvature.Aggregation.OrientedGram
