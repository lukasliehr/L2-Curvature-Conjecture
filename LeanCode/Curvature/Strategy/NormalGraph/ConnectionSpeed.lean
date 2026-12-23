import Curvature.Geometry.BorelNorm
import Curvature.Strategy.NormalGraph.ConnectionArrays
import Curvature.Strategy.NormalGraph.VariationNorm

/-!
# The time derivative of the connection under the lapse evolution

Part 7, `st:fd039-1:connection-speed`. At each time in `[0,S]`, with both
endpoints, the rate of the Cartesian Christoffel symbols is the variation
tensor of `-2nk`. Its metric length is at most `3|∇(nk)|`. The comparison
of one upper and two lower slots in `L²` gives the factor `Q^(9/4)`, and
Hölder's inequality is applied to the product of `dn` and `k`.
-/

open Filter Manifold MeasureTheory Module Set IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X volumeMeasure)
open Harmonic.ExteriorChart (basis)
open Geometry.CurvatureVariation Tensor

local notation "S₃" => 𝓘(ℝ,X)

variable {S Q t : ℝ} {g : ℝ → BilinearField S₃ X} {n : ℝ → X → ℝ} {k : ℝ → BilinearField S₃ X}

local instance (p : X) : FiniteDimensional ℝ (TangentSpace S₃ p) := tangent_finite S₃ p

namespace MetricPath

/-- Joint smoothness in the Cartesian chart gives it in every compatible chart. -/
theorem family (hg : MetricPath S Q g) : Family (Icc 0 S) g := by
  refine ⟨fun t ht => (hg.metric t ht).toSmoothMetric,fun χ hχ => ?_⟩
  have hs : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  have hd := hs.fderiv_of_isOpen χ.open_target (m := ∞) (by simp)
  have hm : MapsTo Prod.snd (Icc 0 S ×ˢ χ.target) χ.target := fun _ hz => hz.2
  have h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × X => coeff g (z.1,χ.symm z.2)) (Icc 0 S ×ˢ χ.target) :=
    hg.smooth.comp (contDiffOn_fst.prodMk (hs.comp contDiffOn_snd hm)) fun z hz => ⟨hz.1,mem_univ _⟩
  have h₂ (u : X) : ContDiffOn ℝ ∞ (fun z : ℝ × X => fderiv ℝ χ.symm z.2 u)
      (Icc 0 S ×ˢ χ.target) := (hd.comp contDiffOn_snd hm).clm_apply contDiffOn_const
  refine contDiffOn_clm_apply.mpr fun u => contDiffOn_clm_apply.mpr fun v => ?_
  refine ((h₁.clm_apply (h₂ u)).clm_apply (h₂ v)).congr fun z hz => ?_
  change g z.1 (χ.symm z.2) (mfderiv S₃ S₃ χ.symm z.2 u) (mfderiv S₃ S₃ χ.symm z.2 v) = _
  rw [mfderiv_eq_fderiv]
  rfl

end MetricPath

theorem local_refl (g : ℝ → BilinearField S₃ X) (x : X) : local' (chartAt X x) g = coeff g := by
  funext z
  ext u v
  change g z.1 z.2 (mfderiv S₃ S₃ (id : X → X) z.2 u) (mfderiv S₃ S₃ (id : X → X) z.2 v) = _
  rw [mfderiv_id]
  rfl

theorem cartesian_basis (x : X) : Atlas.coordinateBasis
    (chart_mem_maximalAtlas (I := S₃) (n := ∞) x) (mem_chart_source X x) basis = basis := by
  ext1 i
  rw [Atlas.coordinateBasis_apply,Atlas.differential_symm_apply]
  change mfderiv S₃ S₃ (id : X → X) x (basis i) = _
  rw [mfderiv_id]
  rfl

/-- Smooth Cartesian coefficients give a smooth tensor field. -/
theorem form_regular (hk : ContDiff ℝ ∞ fun x : X => coeff k (t,x)) :
    RegularOn basis ∞ (ofFormField (k t)) univ := by
  refine (regularOn_ofFormField_iff basis).mpr
    ((Atlas.smoothEntries_iff_preferred basis).mpr fun p => ?_)
  have h : Atlas.coefficients (chartAt X p) (k t) = fun x => coeff k (t,x) :=
    funext fun x => congrFun (local_refl k p) (t,x)
  rw [h]
  exact hk.contDiffAt

theorem ofBilinear_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (c : ℝ)
    (L : V →ₗ[ℝ] Dual ℝ V) : ofBilinear (c • L) = c • ofBilinear L := by
  unfold ofBilinear
  rw [LinearMap.comp_smul,map_smul,map_smul]

theorem ofFormField_smul (f : X → ℝ) (k : BilinearField S₃ X) :
    ofFormField (fun x => f x • k x) = f • ofFormField k := by
  funext x
  exact ofBilinear_smul (f x) (k x).toBilinForm

section Rate

variable (hS : 0 < S) (hg : MetricPath S Q g)
    (he : ∀ t ∈ Icc 0 S, ∀ x (u v : TangentSpace S₃ x),
      HasDerivWithinAt (fun s => g s x u v) (-2 * n t x * k t x u v) (Icc 0 S) t)
    (ht : t ∈ Icc 0 S)
include hS hg he ht

theorem velocity_eq : velocity (Icc 0 S) g t = fun x => (-2 * n t x) • k t x := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  exact ((Interval.closed hS).unique t ht).eq_deriv _
    (hg.family.velocity_apply (.closed hS) ht x u v) (he t ht x u v)

/-- The Cartesian entries of the variation tensor of `-2nk` are the rates of the symbols. -/
theorem rate_entries (x : X) (I : Fin 1 → Fin 3) (J : Fin 2 → Fin 3) :
    components basis 1 2 (variationTensor basis (hg.metric t ht).toSmoothMetric
      (fun x => (-2 * n t x) • k t x) x) (I,J) =
      gammaRate S g t x (basis (J 0)) (basis (J 1)) (I 0) := by
  have h := hg.family.symbols_inChart (.closed hS) ht basis (chart_mem_maximalAtlas (I := S₃) x)
    (mem_univ x) (I 0) (J 0) (J 1)
  rw [local_refl,velocity_eq hS hg he ht] at h
  have hc := inChart_apply basis (chart_mem_maximalAtlas (I := S₃) (n := ∞) x)
    (mem_chart_source X x) (variationTensor basis (hg.metric t ht).toSmoothMetric
      (fun x => (-2 * n t x) • k t x)) ![I 0] ![J 0,J 1]
  rw [cartesian_basis] at hc
  have hI : ![I 0] = I := by funext l; fin_cases l; rfl
  have hJ : ![J 0,J 1] = J := by funext l; fin_cases l <;> rfl
  rw [hI,hJ] at hc h
  exact hc.symm.trans h

end Rate

/-- The length of the differential of a constant multiple. -/
theorem differential_two {h : BilinearField S₃ X} (hh : IsRiemannian S₃ h) {f : X → ℝ}
    (hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f) (x : X) :
    hh.differentialNorm (fun x => -2 * f x) x = 2 * hh.differentialNorm f x := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hh (by simp [X]) x
  have hd : mvfderiv S₃ (fun x => -2 * f x) x = (-2 : ℝ) • mvfderiv S₃ f x := by
    have h := mvfderiv_mul (I := S₃) (x := x) (mdifferentiableAt_const (c := (-2:ℝ)))
      (hf.mdifferentiableAt (by simp))
    rwa [mvfderiv_const,smul_zero,add_zero] at h
  rw [norm_differential hh e,norm_differential hh e,hd]
  refine (Optical.Lapse.arrayNorm_smul (-2) fun i => mvfderiv S₃ f x (e.val i)).trans ?_
  norm_num

/-- The pointwise bound `|∂ₜΓ|_g ≤ 3(|dn||k| + |∇k|)`. -/
theorem variation_le {h κ : BilinearField S₃ X} (hh : IsRiemannian S₃ h) {f : X → ℝ}
    (hf : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ f) (hκ : RegularOn basis ∞ (ofFormField κ) univ)
    (hr : ∀ x, f x ∈ Ioc (0:ℝ) 1) (x : X) :
    hh.tensorNorm (variationTensor basis hh.toSmoothMetric (fun x => (-2 * f x) • κ x) x) ≤
      3 * (hh.tensorNorm (covariantDerivative basis hh.toSmoothMetric (ofFormField κ) x) +
        hh.differentialNorm f x * hh.tensorNorm (ofFormField κ x)) := by
  refine (variation_norm hh).trans ?_
  rw [ofFormField_smul]
  have hs := scaled_derivative hh hκ (x := x) (f := fun x => -2 * f x)
    (contMDiff_const.mul hf)
  rw [differential_two hh hf,abs_mul,abs_of_pos (hr x).1,
    show |(-2:ℝ)| = 2 by norm_num] at hs
  have hn : 0 ≤ hh.tensorNorm (covariantDerivative basis hh.toSmoothMetric (ofFormField κ) x) :=
    Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_right (hr x).2 hn
  linarith only [hs,this]

/-- Comparison of the Euclidean and metric lengths with one upper and two lower slots. -/
theorem array_le {h : BilinearField S₃ X} (hh : IsRiemannian S₃ h) (hQ : 1 ≤ Q)
    (hc : MetricWeights.Comparable h Q) {A : Tensor.Field X X 1 2}
    {Γ : X → Chart.Lin X (Chart.Lin X X)}
    (he : ∀ x I J, components basis 1 2 (A x) (I,J) = Γ x (basis (J 0)) (basis (J 1)) (I 0)) :
    eLpNorm (fun x => connArray (Γ x)) 2 volume ≤ ENNReal.ofReal (Q ^ (9/4:ℝ)) *
      eLpNorm (fun x => hh.tensorNorm (A x)) 2 (volumeMeasure hh) := by
  have hP : 0 < Q ^ (9/4:ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) _
  have hx := (MetricWeights.extended hh hQ hc (fun x (_ : Unit) => A x) 2).1
  have e₁ : (((1+2 : ℕ) : ℝ))/2 + 3/(2*(2:ℝ≥0∞).toReal) = 9/4 := by norm_num
  rw [e₁] at hx
  let φ : (Fin 1 → Fin 3) × (Fin 2 → Fin 3) ≃ (Fin 3 × Fin 3) × Fin 3 :=
    ⟨fun z => ((z.2 0,z.2 1),z.1 0),fun q => (![q.2],![q.1.1,q.1.2]),
      fun z => Prod.ext (funext fun l => by fin_cases l; rfl)
        (funext fun l => by fin_cases l <;> rfl),fun _ => rfl⟩
  have e₂ (x : X) : MetricWeights.cartesian (fun _ : Unit => A x) = ‖connArray (Γ x)‖ := by
    rw [MetricWeights.cartesian,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)]
    exact (Atoms.ArraySlot.reindex φ _ _ fun z => (he x z.1 z.2).symm).symm
  have e₃ (x : X) : MetricWeights.length hh x (fun _ : Unit => A x) = hh.tensorNorm (A x) := by
    rw [MetricWeights.length,Fintype.sum_unique]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  simp only [e₂,e₃,← MetricWeights.volume_eq hh,eLpNorm_norm] at hx
  rwa [ENNReal.ofReal_inv_of_pos hP,ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hP).ne'
    ENNReal.ofReal_ne_top] at hx

private theorem integrated {μ : Measure X} {A D d K : X → ℝ} (hD : Continuous D)
    (hd : Continuous d) (hK : Continuous K) (h₀ : ∀ x, 0 ≤ A x)
    (h : ∀ x, A x ≤ 3 * (D x + d x * K x)) : eLpNorm A 2 μ ≤
      ENNReal.ofReal 3 * (eLpNorm D 2 μ + eLpNorm d 3 μ * eLpNorm K 6 μ) := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₁ : eLpNorm A 2 μ ≤ eLpNorm ((3:ℝ) • (D + d • K)) 2 μ :=
    eLpNorm_mono_real fun x => by
      rw [Real.norm_of_nonneg (h₀ x)]
      exact h x
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal (by norm_num)] at h₁
  refine h₁.trans (mul_le_mul_right ((eLpNorm_add_le hD.aestronglyMeasurable
    (hd.smul hK).aestronglyMeasurable (by norm_num)).trans (add_le_add_right ?_ _)) _)
  exact eLpNorm_smul_le_mul_eLpNorm hK.aestronglyMeasurable hd.aestronglyMeasurable

/-- Lemma `st:fd039-1:connection-speed`. The left side is the Euclidean length of the array
in Lebesgue measure and the right side uses the metric lengths and the metric volume. -/
theorem connection_speed (hS : 0 < S) (hQ : 1 ≤ Q) (hg : MetricPath S Q g)
    (hn : ContDiffOn ℝ ∞ (fun z : ℝ × X => n z.1 z.2) (Icc 0 S ×ˢ univ))
    (hk : ContDiffOn ℝ ∞ (coeff k) (Icc 0 S ×ˢ univ))
    (hr : ∀ t ∈ Icc 0 S, ∀ x, n t x ∈ Ioc (0:ℝ) 1)
    (he : ∀ t ∈ Icc 0 S, ∀ x (u v : TangentSpace S₃ x),
      HasDerivWithinAt (fun s => g s x u v) (-2 * n t x * k t x u v) (Icc 0 S) t)
    (ht : t ∈ Icc 0 S) :
    let hh := hg.metric t ht
    let norm (q : ℝ≥0∞) (f : X → ℝ) := eLpNorm f q (volumeMeasure hh)
    eLpNorm (fun x => connArray (gammaRate S g t x)) 2 volume ≤
      ENNReal.ofReal (3 * Q ^ (9/4:ℝ)) *
        (norm 2 (fun x => hh.tensorNorm
          (covariantDerivative basis hh.toSmoothMetric (ofFormField (k t)) x)) +
        norm 3 (hh.differentialNorm (n t)) *
          norm 6 (fun x => hh.tensorNorm (ofFormField (k t) x))) := by
  intro hh norm
  have hN : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ (n t) := contMDiff_iff_contDiff.mpr (contDiffOn_univ.mp
    (hn.comp (contDiffOn_const.prodMk contDiffOn_id) fun x _ => ⟨ht,mem_univ x⟩))
  have hK : RegularOn basis ∞ (ofFormField (k t)) univ := form_regular (contDiffOn_univ.mp
    (hk.comp (contDiffOn_const.prodMk contDiffOn_id) fun x _ => ⟨ht,mem_univ x⟩))
  refine (array_le hh hQ (hg.comparable t ht) (rate_entries hS hg he ht)).trans
    ((mul_le_mul_right (integrated
      (hh.continuous_tensorNorm_regular 
        (smooth_covariantDerivative hh.toSmoothMetric isOpen_univ hK).coarea)
      (hh.continuous_differentialNorm (hN.of_le (by simp)))
      (hh.continuous_tensorNorm_regular hK.coarea)
      (fun x => Real.sqrt_nonneg _) (variation_le hh hN hK (hr t ht))) _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hQ) _),
    mul_comm (Q ^ (9/4:ℝ))]

end Curvature.Strategy.NormalGraph
