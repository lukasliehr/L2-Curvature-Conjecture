import Curvature.Aggregation.OrientedGram.AnnularWeights
import Curvature.TransportCap.Coarea

/-!
# Cap fields and their Gram product

Lemma `st:fd143-1:cap-gram`. Let `m, ψ : X × 𝒜 → ℝ` be continuous on the product of a Hausdorff
space with the annulus `𝒜 = {Λ/2 ≤ |ξ| ≤ 2Λ}`, with `m = 0` off a compact set `K` of finite
measure. For a Borel weight `h ∈ L¹(𝒜)` the field `V(x) = ∫_𝒜 e^{iψ(x,ξ)} m(x,ξ) h(ξ) dξ`
converges absolutely at every point and is a Borel field in `L²(μ)`. The product `V conj V'` of two
fields whose weights vanish off compact subsets of the annulus is in `L¹(μ)`, and at every point it
is the absolutely convergent integral over the product of these two subsets.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space)
open Spectral (annulus annulus_support)

variable {X : Type*}

/-- The integrand `e^{iψ(x,ξ)} m(x,ξ) h(ξ)` of a cap field. -/
def capIntegrand (ψ m : X → Space → ℝ) (h : Space → ℂ) (x : X) (ξ : Space) : ℂ :=
  Complex.exp (Complex.I * (ψ x ξ : ℂ)) * ((m x ξ : ℂ) * h ξ)

/-- The cap field `V(x) = ∫_𝒜 e^{iψ(x,ξ)} m(x,ξ) h(ξ) dξ`. -/
def capField (Λ : ℝ) (ψ m : X → Space → ℝ) (h : Space → ℂ) (x : X) : ℂ :=
  ∫ ξ in annulus Λ, capIntegrand ψ m h x ξ

theorem capIntegrand_norm (ψ m : X → Space → ℝ) (h : Space → ℂ) (x : X) (ξ : Space) :
    ‖capIntegrand ψ m h x ξ‖ = |m x ξ| * ‖h ξ‖ := by
  rw [capIntegrand,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {Λ : ℝ} {μ : Measure X}
    {K : Set X} {m ψ : X → Space → ℝ} {h h' : Space → ℂ}

section Field

variable (hΛ : 0 < Λ) (hK : IsCompact K)
    (hm : ContinuousOn (fun p : X × Space => m p.1 p.2) (univ ×ˢ annulus Λ))
    (hψ : ContinuousOn (fun p : X × Space => ψ p.1 p.2) (univ ×ˢ annulus Λ))
    (h₀ : ∀ x ∉ K, ∀ ξ ∈ annulus Λ, m x ξ = 0)
include hΛ

omit [MeasurableSpace X] [BorelSpace X] in
include hK hm h₀ in
/-- The amplitude is bounded by a constant on `K` and zero off `K`. -/
theorem amplitude_bound : ∃ C, 0 ≤ C ∧ ∀ x, ∀ ξ ∈ annulus Λ, |m x ξ| ≤ K.indicator (fun _ => C) x
    := by
  obtain ⟨C,hC⟩ := (hK.prod (annulus_support hΛ).compact).exists_bound_of_continuousOn
    (hm.mono (prod_mono_left (subset_univ K)))
  refine ⟨max C 0,le_max_right _ _,fun x ξ hξ => ?_⟩
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact (hC (x,ξ) ⟨hx,hξ⟩).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx,h₀ x hx ξ hξ,abs_zero]

include hm hψ in
/-- The integrand is jointly Borel on the product with the annulus, extended by zero. -/
theorem capIntegrand_borel (hh : Measurable h) : Measurable fun p : X × Space =>
    (univ ×ˢ annulus Λ).indicator (fun p : X × Space => capIntegrand ψ m h p.1 p.2) p := by
  have hA : MeasurableSet (univ ×ˢ annulus Λ : Set (X × Space)) :=
    .prod .univ (annulus_support hΛ).compact.measurableSet
  have c₁ : ContinuousOn (fun p : X × Space => Complex.exp (Complex.I * (ψ p.1 p.2 : ℂ)))
      (univ ×ˢ annulus Λ) := Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hψ))
  have c₂ : ContinuousOn (fun p : X × Space => (m p.1 p.2 : ℂ)) (univ ×ˢ annulus Λ) :=
    Complex.continuous_ofReal.comp_continuousOn hm
  have h₁ := TransportCap.extend_measurable hA
    (continuousOn_iff_continuous_restrict.mp c₁).measurable
  have h₂ := TransportCap.extend_measurable hA
    (continuousOn_iff_continuous_restrict.mp c₂).measurable
  convert (h₁.mul h₂).mul (hh.comp measurable_snd) using 1
  funext p
  by_cases hp : p ∈ (univ ×ˢ annulus Λ : Set (X × Space))
  · simp only [Pi.mul_apply,indicator_of_mem hp,Function.comp_apply,capIntegrand,mul_assoc]
  · simp only [Pi.mul_apply,indicator_of_notMem hp,zero_mul]

variable (hh : Measurable h) (hi : IntegrableOn h (annulus Λ))
include hK hm hψ h₀ hh hi

/-- The cap integral converges absolutely at every point, and it defines a Borel field that is
bounded on `K` and zero off `K`. -/
theorem cap_field_bound : (∀ x, IntegrableOn (capIntegrand ψ m h x) (annulus Λ)) ∧
    Measurable (capField Λ ψ m h) ∧
    ∃ C, 0 ≤ C ∧ ∀ x, ‖capField Λ ψ m h x‖ ≤ K.indicator (fun _ => C) x := by
  have hA := (annulus_support hΛ).compact.measurableSet
  have hb := capIntegrand_borel hΛ hm hψ hh
  have he (x : X) (ξ : Space) : (univ ×ˢ annulus Λ).indicator
      (fun p : X × Space => capIntegrand ψ m h p.1 p.2) (x,ξ) =
        (annulus Λ).indicator (capIntegrand ψ m h x) ξ := by
    by_cases hξ : ξ ∈ annulus Λ
    · rw [indicator_of_mem hξ,indicator_of_mem (show (x,ξ) ∈ (univ ×ˢ annulus Λ : Set (X × Space))
        from ⟨mem_univ x,hξ⟩)]
    · rw [indicator_of_notMem hξ,indicator_of_notMem fun hp => hξ hp.2]
  obtain ⟨C,hC,hc⟩ := amplitude_bound hΛ hK hm h₀
  have hn (x : X) (ξ : Space) (hξ : ξ ∈ annulus Λ) :
      ‖capIntegrand ψ m h x ξ‖ ≤ K.indicator (fun _ => C) x * ‖h ξ‖ := by
    rw [capIntegrand_norm]
    exact mul_le_mul_of_nonneg_right (hc x ξ hξ) (norm_nonneg _)
  have h₁ (x : X) : IntegrableOn (capIntegrand ψ m h x) (annulus Λ) := by
    have hs : AEStronglyMeasurable (capIntegrand ψ m h x) (volume.restrict (annulus Λ)) := by
      refine (hb.comp (measurable_prodMk_left (x := x))).aestronglyMeasurable.congr ?_
      exact (ae_restrict_mem hA).mono fun ξ hξ => (he x ξ).trans (indicator_of_mem hξ _)
    exact (hi.norm.const_mul (K.indicator (fun _ => C) x)).mono' hs
      ((ae_restrict_mem hA).mono fun ξ hξ => hn x ξ hξ)
  refine ⟨h₁,?_,C * ∫ ξ in annulus Λ, ‖h ξ‖,
    mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _),fun x => ?_⟩
  · have h₂ := (hb.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Space))).measurable
    convert h₂ using 1
    funext x
    simp only [he]
    exact (integral_indicator hA).symm
  · have h₃ : ‖capField Λ ψ m h x‖ ≤ ∫ ξ in annulus Λ, K.indicator (fun _ => C) x * ‖h ξ‖ :=
      norm_integral_le_of_norm_le (hi.norm.const_mul _) ((ae_restrict_mem hA).mono fun ξ hξ =>
        hn x ξ hξ)
    rw [integral_const_mul] at h₃
    refine h₃.trans_eq ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,indicator_of_mem hx]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]

/-- The cap field is a Borel function in `L²(μ)`. -/
theorem cap_field_square [T2Space X] (hμ : μ K < ⊤) : MemLp (capField Λ ψ m h) 2 μ := by
  obtain ⟨-,h₁,C,hC,h₂⟩ := cap_field_bound hΛ hK hm hψ h₀ hh hi
  refine (memLp_indicator_const 2 hK.measurableSet C (.inr hμ.ne)).mono
    h₁.aestronglyMeasurable (.of_forall fun x => (h₂ x).trans (le_abs_self _))

end Field

/-- Lemma `st:fd143-1:cap-gram`. For two Borel weights in `L¹(𝒜)` that vanish off compact subsets
`A, A'` of the annulus, the cap integrals converge absolutely at every point, the fields `V, V'` are
Borel and in `L²(μ)`, the product `V conj V'` is in `L¹(μ)`, and at every point it is the
absolutely convergent integral of `e^{i(ψ(x,ξ)-ψ(x,ξ'))} m(x,ξ) m(x,ξ') h(ξ) conj (h'(ξ'))` over
`A × A'` for the product of the pulled back annular measures. -/
theorem cap_gram [T2Space X] (hΛ : 1 ≤ Λ) (hK : IsCompact K) (hμ : μ K < ⊤)
    (hm : ContinuousOn (fun p : X × Space => m p.1 p.2) (univ ×ˢ annulus Λ))
    (hψ : ContinuousOn (fun p : X × Space => ψ p.1 p.2) (univ ×ˢ annulus Λ))
    (h₀ : ∀ x ∉ K, ∀ ξ ∈ annulus Λ, m x ξ = 0) {A A' : Set Space} (hA : IsCompact A)
    (hA' : IsCompact A') (hs : A ⊆ annulus Λ) (hs' : A' ⊆ annulus Λ) (hh : Measurable h)
    (hh' : Measurable h') (hi : IntegrableOn h (annulus Λ)) (hi' : IntegrableOn h' (annulus Λ))
    (hz : ∀ ξ ∈ annulus Λ, ξ ∉ A → h ξ = 0) (hz' : ∀ ξ ∈ annulus Λ, ξ ∉ A' → h' ξ = 0) :
    (∀ x, IntegrableOn (capIntegrand ψ m h x) (annulus Λ) ∧
      IntegrableOn (capIntegrand ψ m h' x) (annulus Λ)) ∧
    (Measurable (capField Λ ψ m h) ∧ Measurable (capField Λ ψ m h')) ∧
    (MemLp (capField Λ ψ m h) 2 μ ∧ MemLp (capField Λ ψ m h') 2 μ) ∧
    Integrable (fun x => capField Λ ψ m h x * conj (capField Λ ψ m h' x)) μ ∧
    ∀ x, Integrable (fun z : A × A' => Complex.exp (Complex.I * ((ψ x z.1 - ψ x z.2 : ℝ) : ℂ)) *
        ((m x z.1 : ℂ) * (m x z.2 : ℂ) * (h z.1 * conj (h' z.2))))
          ((annularMeasure Λ A).prod (annularMeasure Λ A')) ∧
      capField Λ ψ m h x * conj (capField Λ ψ m h' x) =
        ∫ z : A × A', Complex.exp (Complex.I * ((ψ x z.1 - ψ x z.2 : ℝ) : ℂ)) *
          ((m x z.1 : ℂ) * (m x z.2 : ℂ) * (h z.1 * conj (h' z.2)))
            ∂(annularMeasure Λ A).prod (annularMeasure Λ A') := by
  have hΛ' := zero_lt_one.trans_le hΛ
  obtain ⟨i₁,b₁,C,hC,c₁⟩ := cap_field_bound hΛ' hK hm hψ h₀ hh hi
  obtain ⟨i₂,b₂,C',hC',c₂⟩ := cap_field_bound hΛ' hK hm hψ h₀ hh' hi'
  refine ⟨fun x => ⟨i₁ x,i₂ x⟩,⟨b₁,b₂⟩,⟨cap_field_square hΛ' hK hm hψ h₀ hh hi hμ,
    cap_field_square hΛ' hK hm hψ h₀ hh' hi' hμ⟩,?_,fun x => ?_⟩
  · have hc : Integrable (K.indicator fun _ => C * C') μ :=
      (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hμ.ne)
    refine hc.mono' (b₁.mul (Complex.continuous_conj.measurable.comp b₂)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [norm_mul,RCLike.norm_conj]
    refine (mul_le_mul (c₁ x) (c₂ x) (norm_nonneg _)
      (indicator_nonneg (fun _ _ => hC) x)).trans_eq ?_
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,zero_mul]
  · have key {B : Set Space} {f : Space → ℂ} (hB : IsCompact B) (hBs : B ⊆ annulus Λ)
        (hf : ∀ ξ ∈ annulus Λ, ξ ∉ B → f ξ = 0)
        (hi : IntegrableOn (capIntegrand ψ m f x) (annulus Λ)) :
        Integrable (fun ξ : B => capIntegrand ψ m f x ξ) (annularMeasure Λ B) ∧
          capField Λ ψ m f x = ∫ ξ : B, capIntegrand ψ m f x ξ ∂annularMeasure Λ B := by
      have hBm := hB.measurableSet
      have e := MeasurableEmbedding.subtype_coe hBm
      have p : MeasurePreserving ((↑) : B → Space) (annularMeasure Λ B) (volume.restrict B) :=
        ⟨measurable_subtype_coe,(annularMeasure_eq hBm hBs).2⟩
      refine ⟨(p.integrable_comp_emb e).mpr (hi.mono_set hBs),?_⟩
      rw [p.integral_comp e (capIntegrand ψ m f x)]
      have hv (ξ : Space) (hξ : ξ ∈ annulus Λ \ B) : capIntegrand ψ m f x ξ = 0 := by
        rw [capIntegrand,hf ξ hξ.1 hξ.2,mul_zero,mul_zero]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (annulus_support hΛ').compact.measurableSet hBs hv
    obtain ⟨j₁,e₁⟩ := key hA hs hz (i₁ x)
    obtain ⟨j₂,e₂⟩ := key hA' hs' hz' (i₂ x)
    haveI := annularMeasure_finite hΛ' hA.measurableSet
    haveI := annularMeasure_finite hΛ' hA'.measurableSet
    have j₃ : Integrable (fun ξ : A' => conj (capIntegrand ψ m h' x ξ)) (annularMeasure Λ A') :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp j₂
    have hf (z : A × A') : Complex.exp (Complex.I * ((ψ x z.1 - ψ x z.2 : ℝ) : ℂ)) *
        ((m x z.1 : ℂ) * (m x z.2 : ℂ) * (h z.1 * conj (h' z.2))) =
          capIntegrand ψ m h x z.1 * conj (capIntegrand ψ m h' x z.2) := by
      have h₁ : conj (Complex.exp (Complex.I * (ψ x z.2 : ℂ))) =
          Complex.exp (-(Complex.I * (ψ x z.2 : ℂ))) := by
        rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul]
      rw [capIntegrand,capIntegrand,map_mul,map_mul,h₁,Complex.conj_ofReal,Complex.ofReal_sub,
        mul_sub,sub_eq_add_neg,Complex.exp_add]
      ring
    simp only [hf]
    refine ⟨j₁.mul_prod j₃,?_⟩
    rw [e₁,e₂,← integral_conj]
    exact (integral_prod_mul (fun ξ : A => capIntegrand ψ m h x ξ)
      fun ξ : A' => conj (capIntegrand ψ m h' x ξ)).symm

end Curvature.Aggregation.OrientedGram
