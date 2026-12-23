import Curvature.Aggregation.OrientedGram.Calculus

/-!
# The first null current of an ordered optical pair

Lemma `st:x3-143:first-current`. For two positively normalized phases `u, u'` of one temporal slab
and `λ, λ' > 0` put `Φ = λu - λ'u'`, `a = b⁻¹`, `s = g(N,N')`, `q = s - 1`, `U = N - sN'` and
`c₊ = ia/(λ'q)`. The current `J₁ = -c₊FG L` satisfies `i dΦ(J₁) = aa'FG`, `n dt(J₁) = -c₊FG` and
`-Div J₁ = c₊((LF)G + F L'G + F U(G) + qF N'G + (τ - Lq/q)FG)`. The identities are proved at every
point at which `F, G` are differentiable and `q ≠ 0`, also on the caps. The vector `U` is
`HessianProjection.Pair.T`. A complexified section is the pair of its real and imaginary part.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Coarea (NullSetting IsC1Map IsC1Field complexPart)
open Optical.HessianProjection (field_differentiable complexDivergence scaledDivergence
  scaledDivergence_apply)
open Optical.HessianProjection.Pair (Φ q_smooth)

/-! ### Complexified sections along one real field -/

section Sections

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The section `zY` of the complexified tangent bundle, as its real and its imaginary part. -/
def complexSection (z : M → ℂ) (Y : ∀ p : M, TangentSpace I p) :
    (∀ p : M, TangentSpace I p) × (∀ p : M, TangentSpace I p) :=
  (fun p => (z p).re • Y p,fun p => (z p).im • Y p)

/-- The complex linear extension of the differential of a real function, `df(V + iW)`. -/
def complexDifferential (f : M → ℝ) (Y : (∀ p : M, TangentSpace I p) × (∀ p : M, TangentSpace I p))
    (p : M) : ℂ :=
  complexPart (mvfderiv I f p (Y.1 p)) (mvfderiv I f p (Y.2 p))

theorem complexDifferential_section (f : M → ℝ) (z : M → ℂ) (Y : ∀ p : M, TangentSpace I p)
    (p : M) : complexDifferential f (complexSection z Y) p = z p * mvfderiv I f p (Y p) := by
  simp only [complexDifferential,complexSection,map_smul,smul_eq_mul,complexPart]
  apply Complex.ext <;> simp

end Sections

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

/-! ### The two generators and the phase -/

omit [IsManifold I ∞ M] in
/-- `L = L' + U + qN'` and `L' = L + V + qN`. -/
theorem generator_split (p : M) : h.L p = h'.L p + U p + q p • h'.N p ∧
    h'.L p = h.L p + V p + q p • h.N p := by
  constructor <;>
    simp only [NullSetting.L,Optical.HessianProjection.Pair.T,Optical.HessianProjection.Pair.V,
      Optical.HessianProjection.Pair.q,sub_smul,one_smul] <;> abel

theorem phase_deriv (l l' : ℝ) (p : M) (v : TangentSpace I p) :
    mvfderiv I (Φ h h' l l') p v = l * mvfderiv I u p v - l' * mvfderiv I u' p v := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h₁ := (h.smooth_u.mdifferentiable p).hasMFDerivAt.const_smul l
  have h₂ := (h'.smooth_u.mdifferentiable p).hasMFDerivAt.const_smul l'
  exact DFunLike.congr_fun (h₁.sub h₂).mfderiv v

/-- `LΦ = λ'a'q` and `L'Φ = -λaq`. -/
theorem phase_generators (ho : h.Optical) (ho' : h'.Optical) (l l' : ℝ) (p : M) :
    mvfderiv I (Φ h h' l l') p (h.L p) = l' * (h'.b p)⁻¹ * q p ∧
      mvfderiv I (Φ h h' l l') p (h'.L p) = -(l * (h.b p)⁻¹ * q p) := by
  have hb := (h.b_pos p).ne'
  have hb' := (h'.b_pos p).ne'
  have h₁ : mvfderiv I u' p (h.L p) = -((h'.b p)⁻¹ * q p) := by
    have hp := h'.N_pair (h.N_tangent p)
    have hs : g p (h'.N p) (h.N p) = Optical.HessianProjection.Pair.s h h' p :=
      h.metric.symm p _ _
    have ht : mvfderiv I u' p (h.T p) = (h'.b p)⁻¹ := ho' p
    rw [hs] at hp
    rw [NullSetting.L,map_add,ht,Optical.HessianProjection.Pair.q,hp]
    field_simp
    ring
  have h₂ : mvfderiv I u p (h'.L p) = -((h.b p)⁻¹ * q p) := by
    have hp := h.N_pair (h'.N_tangent p)
    have hs : g p (h.N p) (h'.N p) = Optical.HessianProjection.Pair.s h h' p := rfl
    have ht : mvfderiv I u p (h'.T p) = (h.b p)⁻¹ := ho p
    rw [hs] at hp
    rw [NullSetting.L,map_add,ht,Optical.HessianProjection.Pair.q,hp]
    field_simp
    ring
  rw [phase_deriv,phase_deriv,h.L_label ho,h'.L_label ho',h₁,h₂]
  constructor <;> ring

/-! ### The coefficient -/

/-- The coefficient `c₊ = ia/(λ'q)` with `a = b⁻¹`. -/
def cPlus (l' : ℝ) (p : M) : ℂ :=
  Complex.I * ((h.b p)⁻¹ : ℝ) / ((l' * q p : ℝ) : ℂ)

omit [IsManifold I ∞ M] in
private theorem cPlus_eq (l' : ℝ) : cPlus h h' l' =
    fun p => Complex.I / l' * (((h.b p * q p)⁻¹ : ℝ) : ℂ) := funext fun p => by
  rw [cPlus]
  push_cast
  rw [mul_inv]
  ring

variable {p : M}

/-- `d(c₊) = -c₊ (d(log b) + dq/q)`. -/
theorem cPlus_deriv (l' : ℝ) (hq : q p ≠ 0) :
    MDifferentiableAt I 𝓘(ℝ,ℂ) (cPlus h h' l') p ∧ ∀ v : TangentSpace I p,
      mvfderiv I (cPlus h h' l') p v = -(cPlus h h' l' p *
        ((mvfderiv I (fun r => Real.log (h.b r)) p v + mvfderiv I q p v / q p : ℝ) : ℂ)) := by
  haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hb := (h.b_pos p).ne'
  have db := h.smooth_b.mdifferentiable p
  have dq := (q_smooth h h').mdifferentiable p
  have hm : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun r => h.b r * q r) p := db.mul dq
  have hφ : HasDerivAt (fun x : ℝ => Complex.I / l' * ((x⁻¹ : ℝ) : ℂ))
      (Complex.I / l' * ((-((h.b p * q p) ^ 2)⁻¹ : ℝ) : ℂ)) (h.b p * q p) :=
    ((hasDerivAt_inv (mul_ne_zero hb hq)).ofReal_comp).const_mul _
  obtain ⟨h₁,h₂⟩ := chain_deriv hm hφ
  rw [cPlus_eq]
  refine ⟨h₁,fun v => (h₂ v).trans ?_⟩
  have hb' : (h.b p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hq' : ((q p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  rw [product_deriv db dq,((reciprocal_deriv db hb).2 v).1,Complex.real_smul]
  push_cast
  field_simp
  ring

/-! ### The first current -/

variable {F G : M → ℂ}

/-- The density `c₊FG` of the first flux. -/
def firstFlux (l' : ℝ) (F G : M → ℂ) (p : M) : ℂ := cPlus h h' l' p * (F p * G p)

/-- The current `J₁ = -c₊FG L`. -/
def firstCurrent (l' : ℝ) (F G : M → ℂ) :
    (∀ p : M, TangentSpace I p) × (∀ p : M, TangentSpace I p) :=
  complexSection (fun p => -firstFlux h h' l' F G p) h.L

/-- The bulk density `B₁ = c₊((LF)G + F L'G + F U(G) + qF N'G + (τ - Lq/q)FG)`. -/
def firstBulk (l' : ℝ) (F G : M → ℂ) (p : M) : ℂ :=
  cPlus h h' l' p * (mvfderiv I F p (h.L p) * G p + F p * mvfderiv I G p (h'.L p) +
    F p * mvfderiv I G p (U p) + q p * F p * mvfderiv I G p (h'.N p) +
      ((h.tau p - mvfderiv I q p (h.L p) / q p : ℝ) : ℂ) * (F p * G p))

/-- The phase derivative of the first current, `i dΦ(J₁) = aa'FG`. -/
theorem firstCurrent_phase (ho : h.Optical) (ho' : h'.Optical) (l : ℝ) {l' : ℝ} (hl' : l' ≠ 0)
    (hq : q p ≠ 0) : Complex.I * complexDifferential (Φ h h' l l') (firstCurrent h h' l' F G) p =
      ((h.b p)⁻¹ : ℝ) * ((h'.b p)⁻¹ : ℝ) * (F p * G p) := by
  have h₁ : (l' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl'
  have h₂ : ((q p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  rw [firstCurrent,complexDifferential_section,(phase_generators h h' ho ho' l l' p).1,firstFlux,
    cPlus]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- `n dt(J₁) = -c₊FG`. -/
theorem firstCurrent_flux (l' : ℝ) :
    (h.n p : ℂ) * complexDifferential t (firstCurrent h h' l' F G) p =
      -firstFlux h h' l' F G p := by
  have hn : (h.n p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.n_pos p).ne'
  rw [firstCurrent,complexDifferential_section,h.L_time]
  push_cast
  field_simp

/-- The bulk density of the first current, `-Div J₁ = B₁`, at every point at which `F` and `G` are
differentiable. -/
theorem firstCurrent_divergence (ho : h.Optical) (l' : ℝ) (hq : q p ≠ 0)
    (hF : MDifferentiableAt I 𝓘(ℝ,ℂ) F p) (hG : MDifferentiableAt I 𝓘(ℝ,ℂ) G p) :
    -complexDivergence h.metric.toSmoothMetric (firstCurrent h h' l' F G).1
      (firstCurrent h h' l' F G).2 p = firstBulk h h' l' F G p := by
  obtain ⟨dc,hc⟩ := cPlus_deriv h h' l' hq
  have dFG : MDifferentiableAt I 𝓘(ℝ,ℂ) (fun r => F r * G r) p := hF.mul hG
  have dz : MDifferentiableAt I 𝓘(ℝ,ℂ) (firstFlux h h' l' F G) p := dc.mul dFG
  have dn : MDifferentiableAt I 𝓘(ℝ,ℂ) (fun r => -firstFlux h h' l' F G r) p := dz.neg
  have hn (v : TangentSpace I p) : mvfderiv I (fun r => -firstFlux h h' l' F G r) p v =
      -mvfderiv I (firstFlux h h' l' F G) p v := by
    have h₀ : mvfderiv I (-firstFlux h h' l' F G) p = -mvfderiv I (firstFlux h h' l' F G) p :=
      mvfderiv_neg
    exact DFunLike.congr_fun h₀ v
  have hz (v : TangentSpace I p) : mvfderiv I (firstFlux h h' l' F G) p v =
      cPlus h h' l' p * (F p * mvfderiv I G p v + G p * mvfderiv I F p v) +
        F p * G p * mvfderiv I (cPlus h h' l') p v := by
    rw [← product_deriv hF hG]
    exact product_deriv dc dFG v
  have hd : complexDivergence h.metric.toSmoothMetric (firstCurrent h h' l' F G).1
      (firstCurrent h h' l' F G).2 p =
        scaledDivergence h.metric.toSmoothMetric (fun r => -firstFlux h h' l' F G r) h.L p := rfl
  have hs : mvfderiv I G p (h.L p) = mvfderiv I G p (h'.L p) + mvfderiv I G p (U p) +
      q p * mvfderiv I G p (h'.N p) := by
    rw [(generator_split h h' p).1,map_add,map_add,map_smul,Complex.real_smul]
  rw [hd,scaledDivergence_apply _ dn (field_differentiable h.smooth_L p),
    generator_divergence h ho,hn,hz,hc,hs,firstFlux,firstBulk]
  push_cast
  ring

end Pointwise

/-! ### First-order regularity up to the caps -/

section Regularity

variable {E V₀ H₀ M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H₀} [ChartedSpace H₀ M] [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t u u' : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V₀ (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V₀) I g J t P j u) (h' : NullSetting (V := V₀) I g J t P j u')

/-- The coefficient `c₊` is C¹ up to the caps when `q` has no zero. -/
theorem cPlus_c1 (l' : ℝ) (hq : ∀ p, Optical.HessianProjection.Pair.q h h' p ≠ 0) :
    IsC1Map I (cPlus h h' l') := by
  rw [cPlus_eq]
  have hm : IsC1Map I fun p => h.b p * Optical.HessianProjection.Pair.q h h' p :=
    (h.smooth_b.mul (q_smooth h h')).map
  refine c1_comp (φ := fun x : ℝ => Complex.I / l' * ((x⁻¹ : ℝ) : ℂ)) hm
    (isOpen_compl_singleton (x := (0 : ℝ))) ?_ fun p => mul_ne_zero (h.b_pos p).ne' (hq p)
  exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_inv ℝ))

/-- Lemma `st:x3-143:first-current`: for `F, G` of class C¹ up to the caps and `q ≠ 0` everywhere
the current `J₁ = -c₊FG L` is C¹ up to the caps, `i dΦ(J₁) = aa'FG`, `n dt(J₁) = -c₊FG`, and
`-Div J₁` is the density `B₁`. The last two identities are `Div (aL) = aτ` and `□u = -aτ`. -/
theorem first_current (ho : h.Optical) (ho' : h'.Optical)
    (hq : ∀ p, Optical.HessianProjection.Pair.q h h' p ≠ 0) (l : ℝ) {l' : ℝ} (hl' : 0 < l')
    {F G : M → ℂ} (hF : IsC1Map I F) (hG : IsC1Map I G) :
    IsC1Field I (firstCurrent h h' l' F G).1 ∧ IsC1Field I (firstCurrent h h' l' F G).2 ∧
    (∀ p, Complex.I * complexDifferential (Φ h h' l l') (firstCurrent h h' l' F G) p =
      ((h.b p)⁻¹ : ℝ) * ((h'.b p)⁻¹ : ℝ) * (F p * G p)) ∧
    (∀ p, (h.n p : ℂ) * complexDifferential t (firstCurrent h h' l' F G) p =
      -(cPlus h h' l' p * (F p * G p))) ∧
    (∀ p, -complexDivergence h.metric.toSmoothMetric (firstCurrent h h' l' F G).1
      (firstCurrent h h' l' F G).2 p = firstBulk h h' l' F G p) ∧
    ∀ p, Current.divergence h.metric.toSmoothMetric (fun r => (h.b r)⁻¹ • h.L r) p =
        (h.b p)⁻¹ * h.tau p ∧
      h.metric.toSmoothMetric.wave u p = -((h.b p)⁻¹ * h.tau p) := by
  have hz : IsC1Map I fun p => -firstFlux h h' l' F G p :=
    ((cPlus_c1 h h' l' hq).mul (hF.mul hG)).linear (-ContinuousLinearMap.id ℝ ℂ)
  have hJ := c1_scaled hz h.smooth_L.c1
  exact ⟨hJ.1,hJ.2,fun p => firstCurrent_phase h h' ho ho' l hl'.ne' (hq p),
    fun p => firstCurrent_flux h h' l',fun p => firstCurrent_divergence h h' ho l' (hq p)
      (hF.differentiable p) (hG.differentiable p),wave_identities h ho⟩

end Regularity

end Curvature.Aggregation.OrientedGram
