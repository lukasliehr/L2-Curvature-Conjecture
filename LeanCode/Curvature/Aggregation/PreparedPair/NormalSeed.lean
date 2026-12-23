import Curvature.Aggregation.OrientedGram.Commutator
import Curvature.Aggregation.OrientedGram.FirstCurrent
import Curvature.Measure.Coarea.NullTransport.Adjoint
import Curvature.Optical.HessianProjection.Second.Frame

/-!
# The second adjoint of the compact normal seed

Lemma `st:a23-normal-seed:adjoint` for two arbitrary optical functions `u, u'` on a temporal slab.
With `Φ = λu - λ'u'`, `a = Tu`, `q = s - 1 < 0`, `V = N' - sN` and `G = N'f'` one has
`∫ e^{iΦ} iafG/λ' dV = ∫ e^{iΦ} [(Lf+Vf+qNf)G + fL'G + C_q fG]/(λλ'q) dV
  - [∫ e^{iΦ} fG/(λλ'q) dμ_t]`, where
`C_q = τ' + d - χ(V,V)/q + (ζ+k₁)(V) + qk(N,N)`. All terms are absolutely integrable. The field
`f` is `C¹` with compact support in the closed slab and `f'` is `C²`, both up to the caps. The proof
integrates `Z = fG/(λλ'q)` along the primed generator, for which `L'e^{iΦ} = -iλaq e^{iΦ}`.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.PreparedPair

open Coarea (NullSetting IsC1Map)
open Harmonic (X)
open Optical.HessianProjection (jet frame_rules)
open Optical.HessianProjection.Pair (Φ q_smooth)
open OrientedGram

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t u u' : M → ℝ} {J : Time.Domain} {P : J → Type*}
    [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace X (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := X) I g J t P j u) (h' : NullSetting (V := X) I g J t P j u')

local notation "q" => Optical.HessianProjection.Pair.q h h'
local notation "V" => Optical.HessianProjection.Pair.V h h'

/-- `C_q = τ' + d - χ(V,V)/q + (ζ+k₁)(V) + qk(N,N)`. -/
def seedRate (p : M) : ℝ :=
  h'.tau p + (jet h p).d - (jet h p).chi (V p) (V p) / q p +
    ((jet h p).zeta (V p) + (jet h p).kappa (V p)) + q p * (jet h p).k (h.N p) (h.N p)

/-- `G = N'f'`. -/
def normalSlope (f' : M → ℝ) (p : M) : ℝ := mvfderiv I f' p (h'.N p)

/-- `Z = fG/(λλ'q)`. -/
def seedField (l l' : ℝ) (f f' : M → ℝ) (p : M) : ℝ :=
  f p * normalSlope h' f' p / (l * l' * q p)

/-- The numerator `(Lf+Vf+qNf)G + fL'G + C_q fG`. -/
def seedBulk (f f' : M → ℝ) (p : M) : ℝ :=
  (mvfderiv I f p (h.L p) + mvfderiv I f p (V p) + q p * mvfderiv I f p (h.N p)) *
      normalSlope h' f' p + f p * mvfderiv I (normalSlope h' f') p (h'.L p) +
    seedRate h h' p * f p * normalSlope h' f' p

/-- The factor `e^{iΦ}`. -/
def seedPhase (l l' : ℝ) (p : M) : ℂ := Complex.exp (Complex.I * (Φ h h' l l' p : ℂ))

variable {l l' : ℝ} {f f' : M → ℝ}

theorem normalSlope_c1 (hf' : IsC2Map I f') : IsC1Map I (normalSlope h' f') :=
  hf'.along h'.smooth_N.c1

theorem seedField_c1 (hl : l ≠ 0) (hl' : l' ≠ 0)
    (hq : ∀ p : M, Optical.HessianProjection.Pair.q h h' p ≠ 0) (hf : IsC1Map I f)
    (hf' : IsC2Map I f') : IsC1Map I (seedField h h' l l' f f') := by
  have hi : ContDiffOn ℝ 1 (fun x : ℝ => (l * l' * x)⁻¹) {0}ᶜ :=
    (contDiffOn_const.mul contDiffOn_id).inv fun x hx => mul_ne_zero (mul_ne_zero hl hl') hx
  have h₁ : IsC1Map I fun p => (l * l' * q p)⁻¹ :=
    c1_comp (q_smooth h h').map isOpen_compl_singleton hi hq
  have h₂ : IsC1Map I fun p => f p * normalSlope h' f' p := hf.mul (normalSlope_c1 h' hf')
  exact h₂.mul h₁

/-- The derivative of `Z = fG/(λλ'q)`. -/
theorem seedField_deriv (hl : l ≠ 0) (hl' : l' ≠ 0) (hf : IsC1Map I f) (hf' : IsC2Map I f') {p : M}
    (hq : Optical.HessianProjection.Pair.q h h' p ≠ 0) (v : TangentSpace I p) :
    mvfderiv I (seedField h h' l l' f f') p v =
      f p * normalSlope h' f' p * (mvfderiv I q p v * (-(l * l') / (l * l' * q p) ^ 2)) +
        (l * l' * q p)⁻¹ * (f p * mvfderiv I (normalSlope h' f') p v +
          normalSlope h' f' p * mvfderiv I f p v) := by
  have hG := (normalSlope_c1 h' hf').differentiable p
  have hF := hf.differentiable p
  have hi : HasDerivAt (fun x : ℝ => (l * l' * x)⁻¹) (-(l * l') / (l * l' * q p) ^ 2) (q p) := by
    have h₁ := ((hasDerivAt_id (q p)).const_mul (l * l')).inv
      (mul_ne_zero (mul_ne_zero hl hl') hq)
    rwa [mul_one] at h₁
  have hr := chain_deriv ((q_smooth h h').map.differentiable p) hi
  have hm : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun r => f r * normalSlope h' f' r) p :=
    ((hf.mul (normalSlope_c1 h' hf')).differentiable p)
  have h₂ := product_deriv hm hr.1 v
  rw [hr.2,product_deriv hF hG] at h₂
  exact h₂

/-- `L'Z + (τ' + L'log b')Z = [(Lf+Vf+qNf)G + fL'G + C_q fG]/(λλ'q)`. -/
theorem seed_transport (ho : h.Optical) (ho' : h'.Optical) (hl : l ≠ 0) (hl' : l' ≠ 0)
    (hf : IsC1Map I f) (hf' : IsC2Map I f') {p : M}
    (hq : Optical.HessianProjection.Pair.q h h' p ≠ 0) :
    mvfderiv I (seedField h h' l l' f f') p (h'.L p) +
        h'.expansion p * seedField h h' l l' f f' p =
      seedBulk h h' f f' p / (l * l' * q p) := by
  have hn : h.N p ≠ h'.N p := fun hn => hq <| by
    change g p (h.N p) (h'.N p) - 1 = 0
    rw [← hn,h.N_unit,sub_self]
  have e₄ := (Optical.HessianProjection.Second.second_frame h h' ho ho' p hn).2.2.2
  have e₅ : mvfderiv I f p (h'.L p) = mvfderiv I f p (h.L p) + mvfderiv I f p (V p) +
      q p * mvfderiv I f p (h.N p) := by
    rw [(generator_split h h' p).2,map_add,map_add,map_smul,smul_eq_mul]
  have e₆ := (frame_rules h' ho' p).generator_log
  rw [div_eq_iff hq] at e₄
  rw [seedField_deriv h h' hl hl' hf hf' hq,NullSetting.expansion,e₆,e₄,e₅,seedField,seedBulk,
    seedRate]
  field_simp
  ring

/-- `L'e^{iΦ} = -iλaq e^{iΦ}`. -/
theorem seedPhase_transport (ho : h.Optical) (ho' : h'.Optical) (l l' : ℝ) :
    IsC1Map I (seedPhase h h' l l') ∧ ∀ p, h'.along (seedPhase h h' l l') p =
      -(Complex.I * ((l * (h.b p)⁻¹ * q p : ℝ) : ℂ)) * seedPhase h h' l l' p := by
  have hΦ : IsC1Map I (Φ h h' l l') := by
    have h₁ := (SmoothScalar.constant (I := I) (M := M) l).mul h.smooth_u
    have h₂ := (SmoothScalar.constant (I := I) (M := M) l').mul h'.smooth_u
    exact (h₁.sub h₂).map
  have hc : ContDiff ℝ 1 fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  refine ⟨c1_comp hΦ isOpen_univ hc.contDiffOn fun _ => mem_univ _,fun p => ?_⟩
  have hd : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
      (Complex.exp (Complex.I * (Φ h h' l l' p : ℂ)) * (Complex.I * 1)) (Φ h h' l l' p) :=
    ((Complex.ofRealCLM.hasDerivAt (x := Φ h h' l l' p)).const_mul Complex.I).cexp
  have hr := (chain_deriv (hΦ.differentiable p) hd).2 (h'.L p)
  rw [NullSetting.along]
  refine hr.trans ?_
  rw [(phase_generators h h' ho ho' l l' p).2,Complex.real_smul,seedPhase]
  push_cast
  ring

section Integral

variable [∀ r, IsManifold 𝓘(ℝ,X) ∞ (P r)] (hatlas : HasChartExtensions I I (id : M → M))
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ X)
    {t₁ t₂ : J} (hs : t₁.val < t₂.val)

include hatlas hs in
/-- **Lemma `st:a23-normal-seed:adjoint`.** The second null adjoint of the normal seed of two
optical functions with `g(N,N') < 1`, with all terms absolutely integrable. -/
theorem normal_seed (ho : h.Optical) (ho' : h'.Optical)
    (hV : ∀ p, Optical.HessianProjection.Pair.s h h' p < 1) (hl : 0 < l) (hl' : 0 < l')
    (hf : IsC1Map I f) (hf' : IsC2Map I f') (hK : IsCompact (tsupport f ∩ h'.between t₁ t₂)) :
    IntegrableOn (fun p => seedPhase h h' l l' p *
      (Complex.I * ((h.b p)⁻¹ : ℝ) * f p * normalSlope h' f' p / l')) (h'.between t₁ t₂)
        (h'.toTemporalSlab.dV a) ∧
    IntegrableOn (fun p => seedPhase h h' l l' p *
      ((seedBulk h h' f f' p / (l * l' * q p) : ℝ) : ℂ)) (h'.between t₁ t₂)
        (h'.toTemporalSlab.dV a) ∧
    (∀ r : J, r.val ∈ Icc t₁.val t₂.val →
      Integrable (fun y => seedPhase h h' l l' (j r y) *
        ((f (j r y) * normalSlope h' f' (j r y) / (l * l' * q (j r y)) : ℝ) : ℂ))
          (h'.toTemporalSlab.sliceVolume b r)) ∧
    ∫ p in h'.between t₁ t₂, seedPhase h h' l l' p *
        (Complex.I * ((h.b p)⁻¹ : ℝ) * f p * normalSlope h' f' p / l')
          ∂h'.toTemporalSlab.dV a =
      (∫ p in h'.between t₁ t₂, seedPhase h h' l l' p *
        ((seedBulk h h' f f' p / (l * l' * q p) : ℝ) : ℂ) ∂h'.toTemporalSlab.dV a) -
      ((∫ y, seedPhase h h' l l' (j t₂ y) *
          ((f (j t₂ y) * normalSlope h' f' (j t₂ y) / (l * l' * q (j t₂ y)) : ℝ) : ℂ)
            ∂h'.toTemporalSlab.sliceVolume b t₂) -
        ∫ y, seedPhase h h' l l' (j t₁ y) *
          ((f (j t₁ y) * normalSlope h' f' (j t₁ y) / (l * l' * q (j t₁ y)) : ℝ) : ℂ)
            ∂h'.toTemporalSlab.sliceVolume b t₁) := by
  have hq (p : M) : q p ≠ 0 := (sub_neg.mpr (hV p)).ne
  have hZ := seedField_c1 h h' hl.ne' hl'.ne' hq hf hf'
  have hZ' : IsC1Map I fun p => (seedField h h' l l' f f' p : ℂ) :=
    hZ.linear Complex.ofRealCLM
  obtain ⟨hw,hd⟩ := seedPhase_transport h h' ho ho' l l'
  have hc : IsClosed (h'.between t₁ t₂) := isClosed_Icc.preimage h'.smooth_t.map.continuous
  have hs' : Function.support (fun p => (seedField h h' l l' f f' p : ℂ)) ⊆
      Function.support f := fun p hp h₀ => hp <| by
    have h₁ : f p = 0 := h₀
    simp only [seedField,h₁,zero_mul,zero_div,Complex.ofReal_zero]
  have hK' : IsCompact (tsupport (fun p => (seedField h h' l l' f f' p : ℂ)) ∩
      tsupport (seedPhase h h' l l') ∩ h'.between t₁ t₂) :=
    hK.of_isClosed_subset (((isClosed_tsupport _).inter (isClosed_tsupport _)).inter hc)
      fun p hp => ⟨closure_mono hs' hp.1.1,hp.2⟩
  obtain ⟨i₁,i₂,i₃,he⟩ := h'.volume_adjoint hatlas a b hs ho' hZ' hw hK'
  have hl₀ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hl₁ : (l' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl'.ne'
  have e₁ (p : M) : (seedField h h' l l' f f' p : ℂ) * h'.along (seedPhase h h' l l') p =
      -(seedPhase h h' l l' p *
        (Complex.I * ((h.b p)⁻¹ : ℝ) * f p * normalSlope h' f' p / l')) := by
    have h₀ : (q p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq p)
    rw [hd,seedField]
    push_cast
    field_simp
  have e₂ (p : M) : seedPhase h h' l l' p *
      (h'.along (fun p => (seedField h h' l l' f f' p : ℂ)) p +
        (h'.expansion p : ℂ) * (seedField h h' l l' f f' p : ℂ)) =
      seedPhase h h' l l' p * ((seedBulk h h' f f' p / (l * l' * q p) : ℝ) : ℂ) := by
    have h₁ : h'.along (fun p => (seedField h h' l l' f f' p : ℂ)) p =
        ((mvfderiv I (seedField h h' l l' f f') p (h'.L p) : ℝ) : ℂ) :=
      hZ.linear_deriv Complex.ofRealCLM p (h'.L p)
    rw [h₁,← Complex.ofReal_mul,← Complex.ofReal_add,
      seed_transport h h' ho ho' hl.ne' hl'.ne' hf hf' (hq p)]
  simp only [e₁,e₂,integral_neg] at i₁ i₂ he
  have e₃ (r : J) (y : P r) : (seedField h h' l l' f f' (j r y) : ℂ) *
      seedPhase h h' l l' (j r y) = seedPhase h h' l l' (j r y) *
        ((f (j r y) * normalSlope h' f' (j r y) / (l * l' * q (j r y)) : ℝ) : ℂ) :=
    mul_comm _ _
  simp only [e₃] at i₃ he
  refine ⟨?_,i₂,i₃,?_⟩
  · refine (integrableOn_congr_fun (fun p _ => ?_) hc.measurableSet).mp i₁.neg
    exact neg_neg _
  · linear_combination -he

end Integral

end Curvature.Aggregation.PreparedPair
