import Curvature.Strategy.Bootstrap.Prefix
import Curvature.Strategy.Restrict.Weak
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Derivatives of the potential

For `st:strategyoftheproof:bootstrap`. The quantities with the potential `B` use weak derivatives
of `B` represented by functions. On the open slab the representatives are unique almost
everywhere, since the potential is unique almost everywhere on every leaf. A quantity with `B`
is the infimum of its values over all representatives. It is `+∞` if there are none, and
otherwise its value at any choice of representatives.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature

/-- A smooth function with support in the interior has smooth extensions in all charts. -/
theorem SmoothScalar.of_interior {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] (ha : HasChartExtensions I I (id : M → M)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hs : ∀ p ∈ tsupport f, I.IsInteriorPoint p) :
    SmoothScalar I f := by
  intro p a hp
  by_cases hz : p ∈ tsupport f
  · have hb := mem_extChartAt_source (I := I) p
    obtain ⟨φ,U,D⟩ := ha p a p hp hb
    have hB : ScalarRepresentative I f p p (f ∘ (extChartAt I p).symm)
        (interior (extChartAt I p).target) := by
      refine ⟨isOpen_interior,I.isInteriorPoint_iff.mp (hs p hz),?_,fun q hq hv => ?_⟩
      · exact contMDiffOn_iff_contDiffOn.mp ((hf.comp_contMDiffOn
          (contMDiffOn_extChartAt_symm p)).mono interior_subset)
      · exact congrArg f ((extChartAt I p).left_inv hq)
    exact ⟨_,_,hB.comp D hp⟩
  · exact ScalarRepresentative.of_zero (notMem_tsupport_iff_eventuallyEq.mp hz) hp

namespace Strategy.Slab

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u})

/-- A null measurable property that holds almost everywhere on every leaf holds almost
everywhere on the slab. -/
theorem ae_of_leaves {P : S.M → Prop} (hm : NullMeasurableSet {p | ¬P p} S.dM)
    (h : ∀ s : S.J, ∀ᵐ z ∂S.μ s, P z.val) : ∀ᵐ p ∂S.dM, P p := by
  obtain ⟨A,hA,hAm,hAe⟩ := hm.exists_measurable_superset_ae_eq
  let N := toMeasurable S.dM (A \ {p | ¬P p})
  have hN : S.dM N = 0 := (measure_toMeasurable _).trans (ae_le_set.mp hAe.le)
  have hQm : MeasurableSet (A \ N) := hAm.diff (measurableSet_toMeasurable _ _)
  have hQ : A \ N ⊆ {p | ¬P p} := fun p hp => by
    by_contra hn
    exact hp.2 (subset_toMeasurable _ _ ⟨hp.1,hn⟩)
  have h₀ : S.dM (A \ N) = 0 := by
    rw [← lintegral_indicator_one hQm,S.integral_product (measurable_one.indicator hQm)]
    refine (setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc fun u hu => ?_).trans
      lintegral_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [(S.flow_volume ⟨u,hu⟩).quasiMeasurePreserving.ae (h ⟨u,hu⟩)] with z hz
    have hz' : S.X (u,z) ∉ A \ N := fun hq => hQ hq hz
    rw [indicator_of_notMem hz',zero_mul]
  refine measure_mono_null (fun p hp => ?_) (measure_union_null h₀ hN)
  by_cases hn : p ∈ N
  · exact Or.inr hn
  · exact Or.inl ⟨hA hp,hn⟩

/-- A property that holds almost everywhere on the slab holds almost everywhere on almost
every leaf. -/
theorem leaves_of_ae {P : S.M → Prop} (h : ∀ᵐ p ∂S.dM, P p) :
    ∀ᵐ u ∂volume.restrict S.J.carrier, ∀ᵐ z ∂S.μ S.zero, P (S.X (u,z)) := by
  let N := toMeasurable S.dM {p | ¬P p}
  have hN : S.dM N = 0 := (measure_toMeasurable _).trans h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  let G : S.M → ℝ≥0∞ := fun p => N.indicator 1 p * ENNReal.ofReal (S.n p)
  have hG : Measurable G := (measurable_one.indicator hNm).mul
    S.n_smooth.mdifferentiable.continuous.measurable.ennreal_ofReal
  have hm : AEMeasurable (fun u => ∫⁻ z, G (S.X (u,z)) ∂S.μ S.zero)
      (volume.restrict S.J.carrier) := by
    refine (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).mpr ?_
    exact (Measurable.lintegral_prod_right' (f := fun y : S.J × S.Leaf S.zero => G (S.home y))
      (hG.comp S.home.continuous.measurable)).aemeasurable
  have hz : ∫⁻ u in S.J.carrier, ∫⁻ z, G (S.X (u,z)) ∂S.μ S.zero = 0 := by
    rw [← hN,← lintegral_indicator_one hNm]
    exact (S.integral_product (measurable_one.indicator hNm)).symm
  filter_upwards [(lintegral_eq_zero_iff' hm).mp hz,ae_restrict_mem measurableSet_Icc] with u hu hJ
  have hs : Measurable fun z : S.Leaf S.zero => G (S.X (u,z)) :=
    hG.comp (S.home.continuous.comp (Continuous.prodMk_right (⟨u,hJ⟩ : S.J))).measurable
  filter_upwards [(lintegral_eq_zero_iff hs).mp hu] with z hz
  by_contra hn
  have hm' : S.X (u,z) ∈ N := subset_toMeasurable _ _ hn
  have hz' : N.indicator 1 (S.X (u,z)) * ENNReal.ofReal (S.n (S.X (u,z))) = 0 := hz
  rw [indicator_of_mem hm',Pi.one_apply,one_mul,ENNReal.ofReal_eq_zero] at hz'
  exact absurd (S.n_pos _) (not_lt.mpr hz')

/-- Leaf norms of functions that agree almost everywhere agree at almost every time. -/
theorem slice_congr {f f' : S.M → ℝ} (h : f =ᵐ[S.dM] f') (q : ℝ≥0∞) :
    S.slice q f =ᵐ[volume.restrict S.J.carrier] S.slice q f' := by
  filter_upwards [S.leaves_of_ae h] with u hu
  exact eLpNorm_congr_ae hu

theorem mixed_congr {f f' : S.M → ℝ} (h : f =ᵐ[S.dM] f') {I : Set ℝ} (hI : I ⊆ S.J.carrier)
    (p q : ℝ≥0∞) : S.mixed I p q f = S.mixed I p q f' :=
  eLpNorm_congr_ae ((S.slice_congr h q).filter_mono (ae_mono (Measure.restrict_mono hI le_rfl)))

/-- The open slab has full measure. -/
theorem ae_inner : ∀ᵐ p ∂S.dM, p ∈ S.inner S.τ := by
  refine measure_mono_null (fun p hp => ?_) S.caps_null
  have hv := S.maximal.values p
  by_contra hn
  have h₁ : S.t p ≠ 0 := fun h => hn (Or.inl h)
  have h₂ : S.t p ≠ S.τ := fun h => hn (Or.inr h)
  exact hp ⟨lt_of_le_of_ne hv.1 h₁.symm,lt_of_le_of_ne hv.2 h₂⟩

variable {S}

/-- The potential is unique almost everywhere on the slab. -/
theorem IsPotential.ae_eq {B B' : Fin 3 × Pair → S.M → ℝ} (hB : S.IsPotential S.J.carrier B)
    (hB' : S.IsPotential S.J.carrier B') {a : Fin 3 × Pair}
    (hi : LocallyIntegrableOn (B a) (S.inner S.τ) S.dM)
    (hi' : LocallyIntegrableOn (B' a) (S.inner S.τ) S.dM) : B a =ᵐ[S.dM] B' a := by
  have hU := (S.inner_open S.τ).measurableSet
  have hm : AEStronglyMeasurable ((S.inner S.τ).indicator fun p => B a p - B' a p) S.dM :=
    (aestronglyMeasurable_indicator_iff hU).mpr
      (hi.aestronglyMeasurable.sub hi'.aestronglyMeasurable)
  have h := S.ae_of_leaves
    (P := fun p => (S.inner S.τ).indicator (fun p => B a p - B' a p) p = 0)
    (nullMeasurableSet_eq_fun hm.aemeasurable aemeasurable_const).compl fun s => by
      filter_upwards [(hB s s.property a).ae_eq (hB' s s.property a)] with z hz
      by_cases hi : z.val ∈ S.inner S.τ
      · rw [indicator_of_mem hi]
        exact sub_eq_zero.mpr hz.symm
      · exact indicator_of_notMem hi _
  filter_upwards [h,S.ae_inner] with p hp hi
  rwa [indicator_of_mem hi,sub_eq_zero] at hp

theorem Test.integrable {G v : S.M → ℝ} (hG : LocallyIntegrableOn G (S.inner S.τ) S.dM)
    (hv : S.Test S.τ v) : Integrable (fun p => G p * v p) S.dM := by
  have h := (hG.integrableOn_compact_subset hv.support hv.compact).mul_continuousOn
    hv.smooth.mdifferentiable.continuous.continuousOn hv.compact
  refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).mp h
  exact subset_tsupport v (right_ne_zero_of_mul hp)

/-- Representatives of weak derivatives are unique almost everywhere. -/
theorem Represents.ae_eq {w : List (Fin 4)} {B B' F F' : S.M → ℝ}
    (hF : S.Represents S.τ w B F) (hF' : S.Represents S.τ w B' F') (hB : B =ᵐ[S.dM] B') :
    F =ᵐ[S.dM] F' := by
  haveI : LocallyCompactSpace S.M := Manifold.locallyCompact_of_finiteDimensional A₄
  have h := (S.inner_open S.τ).ae_eq_zero_of_integral_contMDiff_smul_eq_zero A₄
    (f := fun p => F p - F' p) (hF.target.sub hF'.target) fun v hv hc hs => by
      have hv' : S.Test S.τ v := ⟨SmoothScalar.of_interior S.maximal.space.atlas hv fun p hp =>
        (S.maximal.slab.interior p).mpr (by rw [show S.J.carrier = Icc 0 S.τ from rfl,interior_Icc]
                                            exact hs hp),hc,hs⟩
      have he : ∫ p, F p * v p ∂S.dM = ∫ p, F' p * v p ∂S.dM := by
        rw [hF.equation v hv',hF'.equation v hv']
        exact integral_congr_ae (hB.mono fun p hp => congrArg (· * S.adjWord w v p) hp)
      have hs' := integral_sub (hv'.integrable hF.target) (hv'.integrable hF'.target)
      rw [he,sub_self] at hs'
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)) hs'
      change v p * (F p - F' p) = _
      ring
  filter_upwards [h,S.ae_inner] with p hp hi
  exact sub_eq_zero.mp (hp hi)

variable (S) {κ : Type*}

/-- The functions `F` represent derivatives of the entries `b` of the potential along the words
`w` on the open slab. -/
def PotentialDerivative (w : κ → List (Fin 4)) (b : κ → Fin 3 × Pair) (F : κ → S.M → ℝ) : Prop :=
  ∃ B : Fin 3 × Pair → S.M → ℝ, S.IsPotential S.J.carrier B ∧
    ∀ k, S.Represents S.τ (w k) (B (b k)) (F k)

/-- The value of a quantity with derivatives of the potential, `+∞` if they are not available. -/
def potentialValue (w : κ → List (Fin 4)) (b : κ → Fin 3 × Pair)
    (Φ : (κ → S.M → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (F : κ → S.M → ℝ) (_ : S.PotentialDerivative w b F), Φ F

variable {S} {w : κ → List (Fin 4)} {b : κ → Fin 3 × Pair} {F F' : κ → S.M → ℝ}
    {Φ : (κ → S.M → ℝ) → ℝ≥0∞}

theorem PotentialDerivative.ae_eq (hF : S.PotentialDerivative w b F)
    (hF' : S.PotentialDerivative w b F') (k : κ) : F k =ᵐ[S.dM] F' k := by
  obtain ⟨B,hB,h⟩ := hF
  obtain ⟨B',hB',h'⟩ := hF'
  exact (h k).ae_eq (h' k) (hB.ae_eq hB' (h k).source (h' k).source)

/-- The value does not depend on the representatives. -/
theorem potentialValue_eq (hF : S.PotentialDerivative w b F)
    (hΦ : ∀ F', (∀ k, F k =ᵐ[S.dM] F' k) → Φ F = Φ F') : S.potentialValue w b Φ = Φ F :=
  le_antisymm (iInf₂_le F hF) (le_iInf₂ fun F' hF' => (hΦ F' (hF.ae_eq hF')).le)

theorem potentialValue_top (h : ∀ F, ¬S.PotentialDerivative w b F) :
    S.potentialValue w b Φ = ⊤ :=
  iInf₂_eq_top.mpr fun F hF => (h F hF).elim

end Strategy.Slab
end Curvature
