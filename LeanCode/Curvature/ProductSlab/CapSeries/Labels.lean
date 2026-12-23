import Curvature.ProductSlab.CapSeries.Paired
import Curvature.ProductSlab.RadialIntegral.Result
import Curvature.Recovery.Labels

/-!
# Signed labels of the pairs on an interval

For Lemma `st:fd161-2:cap-series`. The label space is `{±1} ⊔ ({±1} × I)` with counting measure on
the signs and Lebesgue measure on I. The sign labels carry `λ⁻¹(h_in)_σ` with birth at the left
end, the time labels `λ⁻¹(h_s)_σ` with birth s. The integral of the norms in W is the paired budget
`b(h_in) + ∫_I b(h_s) ds`, at most `√2(‖h_in‖ + ∫_I ‖h_s‖ ds)`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular.Frequency (Sign)
open Atoms.Radial (W)
open Impulse (Slab sum_sign)
open Recovery (Labels)

section Finite

variable {J : Set ℝ} (L : Labels J) {E : Type*} [NormedAddCommGroup E] {F : L.Γ → E}

theorem embedding_labels : MeasurableEmbedding (Sum.inl : L.Point → L.Γ) :=
  ⟨Sum.inl_injective,measurable_inl,fun _ h => h.inl_image⟩

variable [Fintype L.Point] [Fintype L.Piece]

theorem integrable_labels : Integrable F L.ν ↔
    ∀ i, Integrable (fun x => F (L.tagged i x)) (L.length i) := by
  have h₁ : Integrable F (Measure.count.map Sum.inl) :=
    ((embedding_labels L).integrable_map_iff).mpr .of_finite
  rw [Labels.ν,integrable_add_measure,Measure.sum_fintype,integrable_finsetSum_measure]
  refine (and_iff_right h₁).trans ⟨fun h i => ?_,fun h i _ => ?_⟩
  · exact (L.tagged_embedding i).integrable_map_iff.mp (h i (Finset.mem_univ i))
  · exact (L.tagged_embedding i).integrable_map_iff.mpr (h i)

/-- Integration over finitely many points and intervals. -/
theorem integral_labels [NormedSpace ℝ E] [CompleteSpace E] (hF : Integrable F L.ν) :
    ∫ γ, F γ ∂L.ν = ∑ i, F (.inl i) + ∑ i, ∫ x, F (L.tagged i x) ∂L.length i := by
  have h := hF
  rw [Labels.ν,integrable_add_measure] at h
  have h₂ := h.2
  rw [Measure.sum_fintype,integrable_finsetSum_measure] at h₂
  rw [Labels.ν,integral_add_measure h.1 h.2,(embedding_labels L).integral_map,integral_count,
    Measure.sum_fintype,integral_finsetSum_measure h₂]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (L.tagged_embedding i).integral_map _)

end Finite

variable {S : ℝ}

/-- The labels `{±1} ⊔ ({±1} × I)`. -/
def capLabels (I : Window S) : Labels (Icc 0 S) where
  Point := Sign
  Piece := Sign
  countablePoint := inferInstance
  countablePiece := inferInstance
  interval _ := Icc I.a I.b
  connected _ := ordConnected_Icc
  subset _ := I.sub

variable (I : Window S)

instance : Fintype (capLabels I).Point := inferInstanceAs (Fintype Sign)
instance : Fintype (capLabels I).Piece := inferInstanceAs (Fintype Sign)

/-- The sign of a label. -/
def capSign (γ : (capLabels I).Γ) : Sign := Sum.elim (fun σ : Sign => σ) (fun q => q.1) γ

/-- The birth of a label, the left end for the signs and s for `(σ,s)`. -/
def capBirth (γ : (capLabels I).Γ) : ℝ := Sum.elim (fun _ : Sign => I.a) (fun q => (q.2 : ℝ)) γ

theorem capSign_measurable : Measurable (capSign I) :=
  (capLabels I).measurable_iff.mpr fun _ => measurable_const

theorem capBirth_measurable : Measurable (capBirth I) :=
  (capLabels I).measurable_iff.mpr fun _ => measurable_subtype_coe

theorem capBirth_mem (γ : (capLabels I).Γ) : capBirth I γ ∈ Icc I.a I.b := by
  rcases γ with σ | ⟨σ,s⟩
  · exact left_mem_Icc.mpr I.lt.le
  · exact s.2

theorem capLabels_mass : (capLabels I).ν univ = ENNReal.ofReal (2 * (1 + (I.b - I.a))) := by
  have h := (capLabels I).lintegral_eq (f := 1) measurable_one
  have hl (i : (capLabels I).Piece) : ∫⁻ _, 1 ∂(capLabels I).length i =
      ENNReal.ofReal (I.b - I.a) := by
    rw [lintegral_one]
    change (volume.comap (Subtype.val : Icc I.a I.b → ℝ)) univ = _
    rw [comap_subtype_coe_apply measurableSet_Icc,image_univ,Subtype.range_coe,Real.volume_Icc]
  have hs (c : ℝ≥0∞) : ∑' _ : Sign, c = c + c := (tsum_fintype _).trans (sum_sign fun _ => c)
  have h₀ : 0 ≤ I.b - I.a := sub_nonneg.mpr I.lt.le
  calc (capLabels I).ν univ = ∫⁻ _, 1 ∂(capLabels I).ν := lintegral_one.symm
    _ = _ := h
    _ = ∑' _ : Sign, (1:ℝ≥0∞) + ∑' _ : Sign, ENNReal.ofReal (I.b - I.a) :=
      congrArg _ (tsum_congr hl)
    _ = _ := by
      rw [hs,hs,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one zero_le_one,
        ← ENNReal.ofReal_add h₀ h₀,← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

instance : IsFiniteMeasure (capLabels I).ν := ⟨(capLabels_mass I).trans_lt ENNReal.ofReal_lt_top⟩

section Integral

variable {E : Type*} [NormedAddCommGroup E] {F : (capLabels I).Γ → E} {K : Sign → ℝ → E}

theorem cap_integrable (h : ∀ σ s, F ((capLabels I).tagged σ s) = K σ s.val) :
    Integrable F (capLabels I).ν ↔ ∀ σ, Integrable (K σ) (stripTime I.a I.b) := by
  refine (integrable_labels _).trans (forall_congr' fun σ => ?_)
  have he : (fun s => F ((capLabels I).tagged σ s)) = K σ ∘ Subtype.val := funext (h σ)
  rw [he]
  have hm : (volume.comap (Subtype.val : Icc I.a I.b → ℝ)).map Subtype.val =
      stripTime I.a I.b := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,Subtype.range_coe]
  rw [← hm]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Icc).integrable_map_iff).symm

theorem cap_integral [NormedSpace ℝ E] [CompleteSpace E]
    (h : ∀ σ s, F ((capLabels I).tagged σ s) = K σ s.val)
    (hK : ∀ σ, Integrable (K σ) (stripTime I.a I.b)) : ∫ γ, F γ ∂(capLabels I).ν =
      ∑ σ : Sign, F (.inl σ) + ∑ σ, ∫ s, K σ s ∂stripTime I.a I.b := by
  refine (integral_labels _ ((cap_integrable I h).mpr hK)).trans (congrArg (_ + ·) ?_)
  refine Finset.sum_congr rfl fun σ _ => (integral_congr_ae (.of_forall (h σ))).trans ?_
  exact integral_subtype_comap measurableSet_Icc (K σ)

end Integral

section Family

variable {Λ : ℝ} {G : Slab S Λ} {η : Ioc (0:ℝ) 1} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X] (D : Impulse.Data G η X)

/-- The coefficients `f_σ = λ⁻¹(h_in)_σ` and `f_{(σ,s)} = λ⁻¹(h_s)_σ`, zero at the origin. -/
def capFamily (k₀ : X) (k : ℝ → X) (γ : (capLabels I).Γ) : W :=
  Sum.elim (fun σ : Sign => pairedInput D σ k₀) (fun q => pairedInput D q.1 (k q.2)) γ

/-- The norm `b(h) = Σ_σ ‖λ⁻¹h_σ‖_W` of a coefficient. -/
def capBudget (k : X) : ℝ := ∑ σ, ‖pairedInput D σ k‖

theorem capBudget_nonneg (k : X) : 0 ≤ capBudget D k := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem capBudget_add (k l : X) : capBudget D (k + l) ≤ capBudget D k + capBudget D l := by
  rw [capBudget,capBudget,capBudget,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun σ _ => (congrArg _ (map_add _ k l)).trans_le (norm_add_le _ _)

theorem capBudget_continuous : Continuous (capBudget D) :=
  continuous_finsetSum _ fun σ _ => (pairedInput D σ).continuous.norm

/-- The sum of the two norms is at most `√2` times the spectral norm. -/
theorem capBudget_le (k : X) : capBudget D k ≤ √2 * ‖k‖ := by
  have hs : ∑ σ, ‖pairedInput D σ k‖ ^ 2 ≤ ‖k‖ ^ 2 := by
    have h : ∑ σ, ENNReal.ofReal (‖pairedInput D σ k‖ ^ 2) ≤ ENNReal.ofReal (‖k‖ ^ 2) := by
      have hσ (σ : Sign) : ENNReal.ofReal (‖pairedInput D σ k‖ ^ 2) =
          eLpNorm (radial (D.spectral k) σ) 2 volume ^ 2 := by
        rw [ENNReal.ofReal_pow (norm_nonneg _),pairedInput_norm,
          ENNReal.ofReal_toReal (paired_memLp D k σ).2.ne]
      simp only [hσ]
      rw [radial_sum,ENNReal.ofReal_pow (norm_nonneg _)]
      exact pow_le_pow_left' (D.dominated k) 2
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  rw [sum_sign] at hs
  rw [capBudget,sum_sign]
  refine (Real.le_sqrt_of_sq_le (y := 2 * ‖k‖ ^ 2) ?_).trans_eq (by
    rw [Real.sqrt_mul zero_le_two,Real.sqrt_sq (norm_nonneg k)])
  exact add_sq_le.trans (mul_le_mul_of_nonneg_left hs zero_le_two)

theorem capBudget_atoms {K' : ℝ} (A : AtomData G.product K' X) (hA : ∀ k, A.spectral k =
    D.spectral k) (k : X) : A.budget k = capBudget D k := by
  rw [A.budget_apply,capBudget]
  exact Finset.sum_congr rfl fun σ _ => by rw [hA,pairedInput_norm]

instance : SecondCountableTopology W := by
  letI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  exact W.store.toHomeomorph.secondCountableTopology

variable {k₀ : X} {k : ℝ → X}

/-- The family is strongly measurable for a strongly measurable family of coefficients. -/
theorem capFamily_measurable (hk : StronglyMeasurable k) :
    StronglyMeasurable (capFamily I D k₀ k) := by
  borelize W
  refine ((capLabels I).measurable_iff.mpr fun σ => ?_).stronglyMeasurable
  exact (((pairedInput D σ).continuous.comp_stronglyMeasurable hk).comp_measurable
    measurable_subtype_coe).measurable

theorem capFamily_integrable (hk : Integrable k (stripTime I.a I.b)) :
    Integrable (capFamily I D k₀ k) (capLabels I).ν :=
  (cap_integrable I (K := fun σ s => pairedInput D σ (k s)) fun _ _ => rfl).mpr fun σ =>
    (pairedInput D σ).integrable_comp hk

theorem capBudget_integrable {μ : Measure ℝ} (hk : Integrable k μ) :
    Integrable (fun s => capBudget D (k s)) μ :=
  integrable_finsetSum _ fun σ _ => ((pairedInput D σ).integrable_comp hk).norm

/-- The budget `∫_Γ ‖f_γ‖_W dν = b(h_in) + ∫_I b(h_s) ds`. -/
theorem capFamily_budget (hk : Integrable k (stripTime I.a I.b)) :
    ∫ γ, ‖capFamily I D k₀ k γ‖ ∂(capLabels I).ν =
      capBudget D k₀ + ∫ s, capBudget D (k s) ∂stripTime I.a I.b := by
  have hi (σ : Sign) := ((pairedInput D σ).integrable_comp hk).norm
  refine (cap_integral I (K := fun σ s => ‖pairedInput D σ (k s)‖) (fun _ _ => rfl) hi).trans ?_
  exact congrArg (capBudget D k₀ + ·) (integral_finsetSum _ fun σ _ => hi σ).symm

/-- The budget is at most `√2(‖h_in‖ + ∫_I ‖h_s‖ ds)`. -/
theorem capFamily_le (hk : Integrable k (stripTime I.a I.b)) :
    ENNReal.ofReal (∫ γ, ‖capFamily I D k₀ k γ‖ ∂(capLabels I).ν) ≤
      ENNReal.ofReal √2 * (‖k₀‖ₑ + ∫⁻ s in Icc I.a I.b, ‖k s‖ₑ) := by
  rw [capFamily_budget I D hk,← ofReal_norm,← ofReal_integral_norm_eq_lintegral_enorm hk,
    ← ENNReal.ofReal_add (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2),mul_add,← integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add (capBudget_le D k₀) (integral_mono
    (capBudget_integrable D hk) (hk.norm.const_mul _) fun s => capBudget_le D (k s)))

/-- The paired budget of the zero-extended family on `{∗} ⊔ [0,S]` is the budget of the signed
labels. -/
theorem paired_budget (hk : Integrable k (stripTime I.a I.b)) :
    ∫ γ, capBudget D (paired k₀ ((Icc I.a I.b).indicator k) γ) ∂birthMeasure S =
      ∫ γ, ‖capFamily I D k₀ k γ‖ ∂(capLabels I).ν := by
  have hi : Integrable ((Icc I.a I.b).indicator k) (stripTime 0 S) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hk).restrict
  have hb : Integrable (fun γ => capBudget D (paired k₀ ((Icc I.a I.b).indicator k) γ))
      (birthMeasure S) := integrable_finsetSum _ fun σ _ =>
    ((pairedInput D σ).integrable_comp (paired_integrable hi)).norm
  rw [capFamily_budget I D hk,integral_births hb]
  refine congrArg (capBudget D k₀ + ·) ?_
  refine (integral_subtype_comap measurableSet_Icc
    fun s => capBudget D ((Icc I.a I.b).indicator k s)).trans ?_
  have he : (fun s => capBudget D ((Icc I.a I.b).indicator k s)) =
      (Icc I.a I.b).indicator fun s => capBudget D (k s) := by
    funext s
    by_cases hs : s ∈ Icc I.a I.b
    · rw [indicator_of_mem hs,indicator_of_mem hs]
    · rw [indicator_of_notMem hs,indicator_of_notMem hs]
      simp [capBudget]
  rw [he,setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr I.sub]

end Family

end Curvature.ProductSlab.FixedPhase
