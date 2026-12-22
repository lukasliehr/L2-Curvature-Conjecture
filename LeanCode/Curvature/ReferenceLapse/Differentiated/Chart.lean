import Curvature.ReferenceLapse.Differentiated.Flux
import Curvature.ReferenceLapse.Differentiated.Push
import Curvature.ReferenceLapse.Low.Energy
import Curvature.ReferenceLapse.Differentiated.Energy
import Curvature.Elliptic.ScalarChart.Inverse

/-!
# The cubic gradient bound in a chart near the identity

For `st:reference-lapse:differentiated:estimates`. In an additional global chart `y` with
`‖g-e‖_∞ ≤ δ_*` the equation `Δw = f - div A` reads `div₀((I+E)Dw) = ρf - div₀(ρA)` against
compact tests, with `‖E‖ ≤ 10δ_*`. The gradient is curl-free and in `L²`, so the flat inverse at
`(p,r) = (3,2)` gives `‖dw‖₃ ≤ C(‖f‖_{3/2}+‖A‖₃)` with a numerical constant.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology RealInnerProductSpace
noncomputable section

namespace Curvature.ReferenceLapse
open Elliptic.Flat (pair pair_congr grad grad_curl grad_smooth flat_inverse source source_values
  scalarCost S T S_bound T_norm above_one)
open Harmonic (X laplacian volumeMeasure)
open MetricWeights (Comparable weight)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] {g : BilinearField I M}
    {y : Diffeomorph I I M X ∞}

/-- The metric in the chart `y` differs from the Euclidean metric by at most `δ_*` in the
essential supremum of the operator norm. -/
def Close (g : BilinearField I M) (y : Diffeomorph I I M X ∞) : Prop :=
  eLpNorm (fun x => euclideanOperator (MetricWeights.matrix (GlobalChart.metric g y) x - 1)) ⊤
    volume ≤ ENNReal.ofReal chartTolerance

theorem operator_continuous {m : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hm : ∀ i j, Continuous fun x => m x i j) : Continuous fun x => euclideanOperator (m x) := by
  let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] X →L[ℝ] X :=
    { toFun := euclideanOperator
      map_add' := fun A B => by
        ext v i
        simp [euclideanOperator_apply,Matrix.add_mulVec]
      map_smul' := fun c A => by
        ext v i
        simp [euclideanOperator_apply,Matrix.smul_mulVec] }
  have hL : Continuous L := L.continuous_of_finiteDimensional
  exact hL.comp (continuous_pi fun i => continuous_pi fun j => hm i j)

variable [IsManifold I ∞ M] (hg : IsRiemannian I g)

include hg in
/-- The bound holds at every point by continuity. -/
theorem close_point (h : Close g y) (x : X) :
    ‖euclideanOperator (MetricWeights.matrix (GlobalChart.metric g y) x - 1)‖ ≤
      chartTolerance := by
  have hc : Continuous fun x =>
      euclideanOperator (MetricWeights.matrix (GlobalChart.metric g y) x - 1) :=
    operator_continuous fun i j =>
      (MetricWeights.matrix_continuous (GlobalChart.riemannian y hg) i j).sub continuous_const
  have ha : ∀ᵐ x ∂(volume : Measure X),
      ‖euclideanOperator (MetricWeights.matrix (GlobalChart.metric g y) x - 1)‖ ≤
        chartTolerance := by
    filter_upwards [ae_le_eLpNormEssSup (μ := (volume : Measure X)) (f := fun x =>
      euclideanOperator (MetricWeights.matrix (GlobalChart.metric g y) x - 1))] with x hx
    rw [← eLpNorm_exponent_top] at hx
    have hb := hx.trans h
    rw [← ofReal_norm] at hb
    exact (ENNReal.ofReal_le_ofReal_iff chartTolerance_pos.le).mp hb
  have hd := (Measure.dense_of_ae ha).closure_eq
  rw [(isClosed_le hc.norm continuous_const).closure_eq] at hd
  exact (Set.ext_iff.mp hd x).mpr (mem_univ x)

include hg in
theorem close_comparable (h : Close g y) : Comparable (GlobalChart.metric g y) 2 := by
  intro x v
  have hb := close_point hg h x
  set m := MetricWeights.matrix (GlobalChart.metric g y) x with hm
  have he : GlobalChart.metric g y x v v - ‖v‖^2 = ⟪v,euclideanOperator (m - 1) v⟫ := by
    rw [euclideanOperator_apply,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
      dotProduct_comm]
    change _ = v.ofLp ⬝ᵥ (m - 1) *ᵥ v.ofLp
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,hm,MetricWeights.quadratic,
      ← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  have h₁ : |GlobalChart.metric g y x v v - ‖v‖^2| ≤ chartTolerance * ‖v‖^2 := by
    rw [he]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hh := (euclideanOperator (m - 1)).le_of_opNorm_le hb v
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by ring)
  have h₂ := mul_le_mul_of_nonneg_right chartTolerance_le (sq_nonneg ‖v‖)
  obtain ⟨hl,hu⟩ := abs_le.mp h₁
  constructor <;> linarith only [hl,hu,h₂,sq_nonneg ‖v‖]

/-- The numerical constant of the cubic bound. -/
def chartFactor : ℝ := 32 * (max (scalarCost 3) 0 + Q 3)

theorem chartFactor_nonneg : 0 ≤ chartFactor :=
  mul_nonneg (by norm_num) (add_nonneg (le_max_right _ _) (Q_pos 3).le)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {w f α : M → ℝ}
    {A : ∀ x : M, TangentSpace I x}

local notation "ν" => volumeMeasure hg

/-- The weak equation in the chart. -/
theorem chart_equation [T2Space M] (hw : ContMDiff I ℝ₀ ∞ w)
    (hA : ContMDiff I (I).tangent 1 (T% A))
    (he : ∀ x, laplacian hg w x = f x - hg.divergence A x) {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) :
    pair (fun x => weight (GlobalChart.metric g y) x • push y (gradient I g w) x) φ =
      -(∫ x, weight (GlobalChart.metric g y) x * f (y.symm x) * φ x) +
        pair (fun x => -(weight (GlobalChart.metric g y) x • push y A x)) φ := by
  have hψ : ContMDiff I ℝ₀ ∞ (φ ∘ y) := hφ.contMDiff.comp y.contMDiff
  have hψk : HasCompactSupport (φ ∘ y) := hk.comp_homeomorph y.toHomeomorph
  obtain ⟨j₁,j₂,e₁⟩ := hg.toSmoothMetric.global_parts b₃ (gradient_field hg hw)
    (hψ.of_le (by simp)) (hψk.inter_right isClosed_closure)
  obtain ⟨j₃,j₄,e₂⟩ := hg.toSmoothMetric.global_parts b₃ hA
    (hψ.of_le (by simp)) (hψk.inter_right isClosed_closure)
  rw [Elliptic.Flat.pair_neg,pair_chart y _ hg hφ,pair_chart y A hg hφ]
  have h₁ : ∫ p, (φ ∘ y) p * f p ∂ν =
      ∫ x, weight (GlobalChart.metric g y) x * f (y.symm x) * φ x := by
    have hm := (GlobalChart.measurePreserving y hg).integral_comp
      y.toHomeomorph.measurableEmbedding fun x => φ x * f (y.symm x)
    refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) (hm.trans ?_)
    · change φ (y p) * f p = φ (y p) * f (y.symm (y p))
      rw [y.symm_apply_apply]
    · rw [integral_withDensity_eq_integral_toReal_smul (MetricWeights.weight_continuous
        (GlobalChart.riemannian y hg)).measurable.ennreal_ofReal
        (.of_forall fun x => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have hr : (ENNReal.ofReal (weight (GlobalChart.metric g y) x)).toReal =
        weight (GlobalChart.metric g y) x := ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
      change (ENNReal.ofReal (weight (GlobalChart.metric g y) x)).toReal *
        (φ x * f (y.symm x)) = _
      rw [hr]
      ring
  have h₂ : ∫ p, (φ ∘ y) p * f p ∂ν = (∫ p, (φ ∘ y) p * laplacian hg w p ∂ν) +
      ∫ p, (φ ∘ y) p * hg.divergence A p ∂ν := by
    refine Eq.trans ?_ (integral_add j₁ j₃)
    refine integral_congr_ae (.of_forall fun p => ?_)
    change _ = (φ ∘ y) p * laplacian hg w p + (φ ∘ y) p * hg.divergence A p
    linear_combination -((φ ∘ y) p) * he p
  have e₁' : ∫ p, (φ ∘ y) p * laplacian hg w p ∂ν =
      -∫ p, mvfderiv I (φ ∘ y) p (gradient I g w p) ∂ν := e₁
  have e₂' : ∫ p, (φ ∘ y) p * hg.divergence A p ∂ν =
      -∫ p, mvfderiv I (φ ∘ y) p (A p) ∂ν := e₂
  rw [← h₁,h₂,e₁',e₂']
  ring

/-- The cubic bound for the differential, with the numerical constant `chartFactor`. -/
theorem chart_cubic (hd : Close g y) (hw : ContMDiff I ℝ₀ ∞ w)
    (md : MemLp (hg.differentialNorm w) 2 ν) (hA : ContMDiff I (I).tangent 1 (T% A))
    (hα : ∀ x, √(g x (A x) (A x)) ≤ α x) (mα : MemLp α 3 ν) (cf : Continuous f)
    (mf : MemLp f (3/2) ν) (he : ∀ x, laplacian hg w x = f x - hg.divergence A x) :
    MemLp (hg.differentialNorm w) 3 ν ∧ N ν 3 (hg.differentialNorm w) ≤
      chartFactor * (N ν (3/2) f + N ν 3 α) := by
  letI := GlobalChart.hausdorff y
  have hR := GlobalChart.riemannian y hg
  have hc := close_comparable hg hd
  have hW : ContDiff ℝ ∞ (w ∘ y.symm) := contMDiff_iff_contDiff.mp (hw.comp y.symm.contMDiff)
  have hwm : MDifferentiable I ℝ₀ w := hw.mdifferentiable (by simp)
  have hL : CoordinateDensity.differentialLength g w = hg.differentialNorm w :=
    funext (GlobalChart.differentialLength_eq hg w)
  have cρ := MetricWeights.weight_continuous hR
  have ρ₁ (x : X) : weight (GlobalChart.metric g y) x ≤ 2 ^ (3/2:ℝ) :=
    (GlobalChart.matrix_bounds y hg one_le_two hc x).1.2
  have ρ₀ (x : X) : 0 ≤ weight (GlobalChart.metric g y) x := Real.sqrt_nonneg _
  let E : X → X →L[ℝ] X := fun x => euclideanOperator
    (√(MetricWeights.matrix (GlobalChart.metric g y) x).det •
      (MetricWeights.matrix (GlobalChart.metric g y) x)⁻¹ - 1)
  have hE : Continuous E := operator_continuous fun i j =>
    (cρ.mul (MetricWeights.inverse_continuous hR i j)).sub continuous_const
  have hs (x : X) : (MetricWeights.matrix (GlobalChart.metric g y) x).IsSymm :=
    Matrix.IsSymm.ext fun i j => by
      simp only [MetricWeights.matrix,Chart.gram_apply]
      exact hR.symm _ _ _
  have hF (x : X) := flux_close (hs x) chartTolerance_le (close_point hg hd x)
  let h : X → ℝ := fun x => weight (GlobalChart.metric g y) x * f (y.symm x)
  let B : X → X := fun x => -(weight (GlobalChart.metric g y) x • push y A x)
  have he₂ {r : ℝ} (hr : r ≤ 3) : (2:ℝ) ^ r ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hr).trans_eq (by norm_num)
  have nh : eLpNorm h (3/2) volume ≤ ENNReal.ofReal (8 * N ν (3/2) f) := by
    have h₁ : eLpNorm h (3/2) volume ≤
        ENNReal.ofReal (2 ^ (3/2:ℝ)) * eLpNorm (f ∘ y.symm) (3/2) volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
      change ‖weight _ x * f (y.symm x)‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (ρ₀ x)]
      exact mul_le_mul_of_nonneg_right (ρ₁ x) (norm_nonneg _)
    have h₂ : eLpNorm (f ∘ y.symm) (3/2) volume ≤
        ENNReal.ofReal (2 ^ (((3:ℕ):ℝ)/(2*(3/2:ℝ≥0∞).toReal))) * eLpNorm f (3/2) ν :=
      CoordinateDensity.eLpNorm_comp_le hg y.symm b₃ one_le_two hc f (3/2)
    refine (h₁.trans (mul_le_mul_right h₂ _)).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),eLpNorm_eq mf,
      ← ENNReal.ofReal_mul (by positivity),← Real.rpow_add two_pos]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (he₂ (by norm_num)) (N_nonneg _))
  have nB : eLpNorm B 3 volume ≤ ENNReal.ofReal (8 * N ν 3 α) := by
    have h₁ : eLpNorm B 3 volume ≤
        ENNReal.ofReal (2 ^ (2:ℝ)) * eLpNorm (α ∘ y.symm) 3 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
      obtain ⟨p,rfl⟩ : ∃ p : M, y p = x := ⟨y.symm x,y.apply_symm_apply x⟩
      have h₂ := push_norm y A two_pos hc p
      have h₃ : α p ≤ ‖(α ∘ y.symm) (y p)‖ := by
        rw [Function.comp_apply,y.symm_apply_apply]
        exact le_abs_self _
      rw [norm_neg,norm_smul,Real.norm_of_nonneg (ρ₀ _)]
      calc
        _ ≤ 2 ^ (3/2:ℝ) * (√2 * √(g p (A p) (A p))) :=
          mul_le_mul (ρ₁ _) h₂ (norm_nonneg _) (by positivity)
        _ ≤ 2 ^ (3/2:ℝ) * (√2 * ‖(α ∘ y.symm) (y p)‖) := by
          gcongr
          exact (hα p).trans h₃
        _ = _ := by
          rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add two_pos]
          norm_num
    have h₂ : eLpNorm (α ∘ y.symm) 3 volume ≤
        ENNReal.ofReal (2 ^ (((3:ℕ):ℝ)/(2*(3:ℝ≥0∞).toReal))) * eLpNorm α 3 ν :=
      CoordinateDensity.eLpNorm_comp_le hg y.symm b₃ one_le_two hc α 3
    refine (h₁.trans (mul_le_mul_right h₂ _)).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),eLpNorm_eq mα,
      ← ENNReal.ofReal_mul (by positivity),← Real.rpow_add two_pos]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (he₂ (by norm_num)) (N_nonneg _))
  have ch : Continuous h := cρ.mul (cf.comp y.symm.continuous)
  have cB : Continuous B := (cρ.smul (push_continuous y A hA)).neg
  have hs₃ : ENNReal.ofReal (source 3) = 3/2 := by
    rw [source_values.2.2.1,Elliptic.ScalarChart.Inverse.three_halves]
  have h₃ : ENNReal.ofReal 3 = 3 := ENNReal.ofReal_ofNat 3
  have h₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have mh : MemLp h (ENNReal.ofReal (source 3)) volume := by
    rw [hs₃]
    exact ⟨ch.aestronglyMeasurable,nh.trans_lt ENNReal.ofReal_lt_top⟩
  have mB : MemLp B (ENNReal.ofReal 3) volume := by
    rw [h₃]
    exact ⟨cB.aestronglyMeasurable,nB.trans_lt ENNReal.ofReal_lt_top⟩
  have mZ : MemLp (grad (w ∘ y.symm)) (ENNReal.ofReal 2) volume := by
    rw [h₂]
    refine ⟨(grad_smooth hW).continuous.aestronglyMeasurable,?_⟩
    refine (CoordinateDensity.gradient_eLpNorm_le hg y.symm b₃ one_le_two hc hwm 2).trans_lt ?_
    rw [hL]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top md.2
  have hp : (3/2:ℝ) < 3 := by norm_num
  have hr : (1:ℝ) < 2 := by norm_num
  haveI : Fact (1 ≤ ENNReal.ofReal 3) := Elliptic.CZ.fact_one (above_one hp)
  haveI : Fact (1 ≤ ENNReal.ofReal 2) := Elliptic.CZ.fact_one hr
  haveI : Fact (1 ≤ ENNReal.ofReal (source 3)) :=
    Elliptic.CZ.fact_one (Elliptic.Flat.source_range hp).1
  have hδ : 0 ≤ 10 * chartTolerance := mul_nonneg (by norm_num) chartTolerance_pos.le
  have T₃ : 10 * chartTolerance * ‖T (above_one hp)‖ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (T_norm _) hδ).trans (tolerance_mul Q_three_le)
  have T₂ : 10 * chartTolerance * ‖T hr‖ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (T_norm _) hδ).trans (tolerance_mul Q_two_le)
  obtain ⟨-,hb⟩ := flat_inverse hp hr hE.aestronglyMeasurable (.of_forall fun x => (hF x).2) T₃ T₂
    (mh.toLp h) (mB.toLp B) mZ (grad_curl hW) fun φ hφ hk => by
      have h₁ : pair (fun x => grad (w ∘ y.symm) x + E x (grad (w ∘ y.symm) x)) φ =
          pair (fun x => weight (GlobalChart.metric g y) x • push y (gradient I g w) x) φ :=
        congrArg (pair · φ) (funext fun x => (push_gradient y hg hw (fun x => (hF x).1) x).symm)
      rw [h₁,chart_equation hg hw hA he hφ hk,pair_congr mB.coeFn_toLp φ]
      refine congrArg (- · + _) (integral_congr_ae ?_)
      filter_upwards [mh.coeFn_toLp] with x hx
      rw [hx]
  have bh : ‖mh.toLp h‖ ≤ 8 * N ν (3/2) f := by
    rw [Lp.norm_toLp,hs₃]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) (N_nonneg _)) nh
  have bB : ‖mB.toLp B‖ ≤ 8 * N ν 3 α := by
    rw [Lp.norm_toLp,h₃]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) (N_nonneg _)) nB
  have b₁ := (S_bound hp (mh.toLp h)).trans
    (mul_le_mul_of_nonneg_left bh (le_max_right (scalarCost 3) 0))
  have b₂ := ((T (above_one hp)).le_of_opNorm_le (T_norm _) (mB.toLp B)).trans
    (mul_le_mul_of_nonneg_left bB (Q_pos 3).le)
  have hZ : eLpNorm (CoordinateDensity.differentialLength g w) 3 ν ≤
      ENNReal.ofReal (2 ^ (1/2 + ((3:ℕ):ℝ)/(2*(3:ℝ≥0∞).toReal))) *
        eLpNorm (grad (w ∘ y.symm)) 3 volume :=
    CoordinateDensity.differential_eLpNorm_le hg y.symm b₃ one_le_two hc hwm 3
  have hq : (2:ℝ) ^ (1/2 + ((3:ℕ):ℝ)/(2*(3:ℝ≥0∞).toReal)) = 2 := by norm_num
  rw [hL,hq] at hZ
  have hb' := (congrArg (fun q => eLpNorm (grad (w ∘ y.symm)) q volume) h₃).symm.trans_le hb
  have h₄ : eLpNorm (hg.differentialNorm w) 3 ν ≤
      ENNReal.ofReal (chartFactor * (N ν (3/2) f + N ν 3 α)) := by
    refine (hZ.trans (mul_le_mul_right hb' _)).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have c₁ : 0 ≤ max (scalarCost 3) 0 := le_max_right _ _
    have c₂ := (Q_pos 3).le
    have n₁ := N_nonneg (μ := ν) (p := 3/2) f
    have n₂ := N_nonneg (μ := ν) (p := 3) α
    have b₃' : ‖T (above_one hp) (mB.toLp B)‖ ≤ Q 3 * (8 * N ν 3 α) := b₂
    rw [chartFactor]
    nlinarith only [b₁,b₃',mul_nonneg c₁ n₂,mul_nonneg c₂ n₁]
  exact ⟨⟨(hg.continuous_differentialNorm (hw.of_le (by simp))).aestronglyMeasurable,
    h₄.trans_lt ENNReal.ofReal_lt_top⟩,N_le (mul_nonneg chartFactor_nonneg
      (add_nonneg (N_nonneg _) (N_nonneg _))) h₄⟩

end Curvature.ReferenceLapse
