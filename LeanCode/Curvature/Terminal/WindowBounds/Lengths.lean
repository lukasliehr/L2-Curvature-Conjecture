import Curvature.Geometry.GlobalChart.Leaf
import Curvature.LeafInverse.Chart
import Curvature.Terminal.Comparability
import Curvature.Terminal.Conversion.Step

/-!
# Geometric lengths and Cartesian components on a leaf with a global chart

For `st:fm198-1:coordinate-curvature`. Let the metric of a leaf be comparable with the Euclidean
metric in a global chart with the constant `Λ ≥ 1`. The length of a covariant tensor of rank q on
the leaf, and of a spacetime tensor with the observer metric, is at most `Λ^{q/2}` times the length
of its components in the basis of the coordinates, where the observer matrix is `diag(1,g)`. With
the density the norms in `L^p` cost at most `Λ^{q/2+3/(2p)}`.
-/

open Filter MeasureTheory Module Set IsManifold Matrix Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.WindowBounds

open DivCurl (TimeOrientation MaximalVacuum)
open Harmonic (X volumeMeasure)
open LeafInverse (globalChart globalChart_atlas scalar_norms)
open MetricWeights (Comparable)

local notation "I" => 𝓘(ℝ,X)

/-- The exponent of the comparison is at most four for the ranks and exponents of the window
size. -/
theorem power_le {Λ : ℝ} (hΛ : 1 ≤ Λ) {q : ℕ} (hq : q ≤ 5) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Λ ^ ((q:ℝ)/2 + 3/(2*p.toReal)) ≤ Λ ^ (4:ℝ) := by
  refine Real.rpow_le_rpow_of_exponent_le hΛ ?_
  have h₁ : (q:ℝ) ≤ 5 := by exact_mod_cast hq
  have h₂ : 3/(2*p.toReal) ≤ 3/2 := by
    rcases eq_or_ne p ⊤ with rfl | ht
    · norm_num
    have h : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- The Euclidean length is at most the sum of the absolute values. -/
theorem length_le_sum {κ : Type*} [Fintype κ] (v : κ → ℝ) : √(∑ i, v i ^ 2) ≤ ∑ i, |v i| := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  refine Eq.trans_le ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (v i))
  exact Finset.sum_congr rfl fun i _ => (sq_abs _).symm

/-- The norm of a function which is bounded by the sum of the absolute values of finitely many
continuous functions. -/
theorem norm_le_sum {κ : Type*} [Fintype κ] {f : X → ℝ} {u : κ → X → ℝ} {C : ℝ}
    (hu : ∀ i, Continuous (u i)) (hf : ∀ y, |f y| ≤ C * ∑ i, |u i y|) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm f p volume ≤ ENNReal.ofReal C * ∑ i, eLpNorm (u i) p volume := by
  have h₁ : eLpNorm f p volume ≤ ENNReal.ofReal C * eLpNorm (fun y => ∑ i, |u i y|) p volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => by
      rw [Real.norm_eq_abs,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact hf y) p
  refine h₁.trans (mul_le_mul_right ?_ _)
  have h₂ := eLpNorm_sum_le (μ := (volume : Measure X)) (s := Finset.univ)
    (f := fun i y => |u i y|) (fun i _ => (hu i).abs.aestronglyMeasurable) hp
  have he : (∑ i, fun y => |u i y|) = fun y => ∑ i, |u i y| := by
    funext y
    rw [Finset.sum_apply]
  rw [he] at h₂
  exact h₂.trans (Finset.sum_le_sum fun i _ => (eLpNorm_norm (u i)).le)

section Spatial

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {γ : BilinearField I M} (z : Diffeomorph I I M X ∞) {Λ : ℝ}

/-- The components in the frame of a global chart. -/
theorem array_chart {q : ℕ} (F : Tensor.Field X M 0 q) (y : X) (A : Fin q → Fin 3) :
    GlobalChart.array z F (z.symm y) (Fin.elim0,A) =
      Tensor.inChart Initial.basis (globalChart z) F Fin.elim0 A y := by
  have h := Tensor.inChart_apply Initial.basis (globalChart_atlas z)
    (show z.symm y ∈ (globalChart z).source from mem_univ _) F Fin.elim0 A
  rw [show globalChart z (z.symm y) = y from z.apply_symm_apply y] at h
  rw [h,GlobalChart.array]
  refine congrArg (fun b => Tensor.components b 0 q (F (z.symm y)) (Fin.elim0,A)) ?_
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [GlobalChart.frame_symm,Basis.map_apply]
  change mfderiv I I z.symm y (GlobalChart.standard y i) =
    mfderiv I I z.symm (z (z.symm y)) (Initial.basis i)
  rw [z.apply_symm_apply]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The norm of a tensor field on the leaf in terms of its components in the global chart. -/
theorem tensor_bound (hγ : IsRiemannian I γ) (hΛ : 1 ≤ Λ)
    (h : Comparable (GlobalChart.metric γ z) Λ) {q : ℕ} (hq : q ≤ 5) (F : Tensor.Field X M 0 q)
    {u : (Fin q → Fin 3) → X → ℝ} (hu : ∀ A, Continuous (u A))
    (he : ∀ A y, Tensor.inChart Initial.basis (globalChart z) F Fin.elim0 A y = u A y)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => hγ.tensorNorm (F x)) p (volumeMeasure hγ) ≤
      ENNReal.ofReal (Λ^(4:ℝ)) * ∑ A, eLpNorm (u A) p volume := by
  have h₁ := (GlobalChart.eLpNorm_bounds z hγ hΛ h F p).2
  rw [zero_add] at h₁
  refine h₁.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (power_le hΛ hq hp)) ?_)
  have h₂ := norm_le_sum (f := fun y => ‖GlobalChart.array z F (z.symm y)‖) (C := 1) hu
    (fun y => ?_) hp
  · rwa [ENNReal.ofReal_one,one_mul,eLpNorm_norm] at h₂
  · rw [one_mul,abs_of_nonneg (norm_nonneg _),EuclideanSpace.norm_eq]
    refine le_trans (le_of_eq ?_) (length_le_sum fun A => u A y)
    congr 1
    rw [Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [array_chart,he,Real.norm_eq_abs,sq_abs]

end Spatial

section Ambient

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    (z : Diffeomorph I I M X ∞) {Λ : ℝ}

/-- The bounds of the observer matrix `diag(1,g)`. -/
theorem observer_bounds (hΛ : 1 ≤ Λ)
    (hz : Comparable (GlobalChart.metric (inducedField I J j g) z) Λ) (p : M)
    (v : EuclideanSpace ℝ Slot) :
    Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ observerMatrix h (globalChart_atlas z)
        (show p ∈ (globalChart z).source from mem_univ p) *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ observerMatrix h (globalChart_atlas z)
        (show p ∈ (globalChart z).source from mem_univ p) *ᵥ v.ofLp ≤ Λ * ‖v‖ ^ 2 := by
  let v' : X := WithLp.toLp 2 fun i : Fin 3 => v i.succ
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + ‖v'‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  have hf : v'.ofLp ⬝ᵥ metric (g := g) (j := j) (globalChart z) (globalChart z p) *ᵥ v'.ofLp =
      GlobalChart.metric (inducedField I J j g) z (z p) v' v' := by
    refine Eq.trans ?_
      (ReferenceLapse.form_matrix (GlobalChart.metric (inducedField I J j g) z) (z p) v' v')
    exact congrArg (fun G => v'.ofLp ⬝ᵥ G *ᵥ v'.ofLp) (Harmonic.gram_metricMatrix _ _ _).symm
  have hb := hz (z p) v'
  have hi : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ
  rw [observerMatrix_form,hn]
  change _ ≤ v 0 ^ 2 + v'.ofLp ⬝ᵥ _ *ᵥ v'.ofLp ∧ v 0 ^ 2 + v'.ofLp ⬝ᵥ _ *ᵥ v'.ofLp ≤ _
  rw [hf]
  constructor <;> nlinarith [hb.1,hb.2,sq_nonneg (v 0)]

/-- The length of an ambient jet in terms of its components in the basis `(T,∂₁,∂₂,∂₃)`. -/
theorem jet_length (hΛ : 1 ≤ Λ)
    (hz : Comparable (GlobalChart.metric (inducedField I J j g) z) Λ) (a : ℕ) (y : X) :
    h.WLength a (z.symm y) ≤ Λ ^ (((4+a : ℕ) : ℝ)/2) *
      ∑ w, |Conversion.frameEntry h (globalChart z) a w y| := by
  have hc := globalChart_atlas z
  have hp : z.symm y ∈ (globalChart z).source := mem_univ _
  have h₀ := zero_lt_one.trans_le hΛ
  letI := tangent_finite J (j (z.symm y))
  have hb := observer_bounds h z hΛ hz (z.symm y)
  have hs (u v : TangentSpace J (j (z.symm y))) := h.ambient.observerFlat_symm (h.unit _) u v
  have hq : ∀ v : EuclideanSpace ℝ Slot, v ≠ 0 →
      0 < v.ofLp ⬝ᵥ observerMatrix h hc hp *ᵥ v.ofLp := fun v hv =>
    lt_of_lt_of_le (mul_pos (inv_pos.mpr h₀) (by positivity)) (hb v).1
  have hG : (observerMatrix h hc hp).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · ext a b
      exact hs _ _
    · rw [star_trivial]
      exact hq (WithLp.toLp 2 v) fun h0 => hv (congrArg WithLp.ofLp h0)
  have hi : LinearIndependent ℝ (chartFrame (j := j) (T := T) hc hp) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have he : v ⬝ᵥ observerMatrix h hc hp *ᵥ v = h.ambient.observerFlat (h.unit (z.symm y))
        (∑ a, v a • chartFrame (j := j) (T := T) hc hp a)
        (∑ b, v b • chartFrame (j := j) (T := T) hc hp b) := by
      simp only [dotProduct,mulVec,observerMatrix,Matrix.of_apply,map_sum,map_smul,
        LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hs (chartFrame hc hp a)]
      ring
    rw [hv,map_zero] at he
    by_contra hn
    push Not at hn
    obtain ⟨a,ha⟩ := hn
    exact (hq (WithLp.toLp 2 v) fun h0 => ha (congrFun (congrArg WithLp.ofLp h0) a)).ne' he
  have hd : Fintype.card Slot = finrank ℝ (TangentSpace J (j (z.symm y))) :=
    (Fintype.card_fin 4).trans h.ambient_dim.symm
  let e : Basis Slot ℝ (TangentSpace J (j (z.symm y))) :=
    basisOfLinearIndependentOfCardEqFinrank hi hd
  have he (a) : e a = chartFrame (j := j) (T := T) hc hp a :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) a
  have hy : globalChart z (z.symm y) = y := z.apply_symm_apply y
  have hw : h.WLength a (z.symm y) ^ 2 = MetricMatrix.squared (observerMatrix h hc hp)
      fun w => Conversion.frameEntry h (globalChart z) a w y := by
    rw [MaximalVacuum.WLength,IsLorentzian.observerNorm,MetricMatrix.norm_sq e _ hs
      fun v hv => h.ambient.observer_positive (h.unit _) hv]
    congr 1
    · ext a b
      simp only [Matrix.of_apply,he,observerMatrix]
    · funext w
      have hf := Conversion.frameEntry_apply h a w hc hp
      rw [hy] at hf
      rw [hf,Tensor.components_eq_evaluate,← Tensor.covariant_apply]
      exact congrArg _ (funext fun k => he (w k))
  have hm := (MatrixNorm.squared_bounds hG (inv_pos.mpr h₀) hb fun w =>
    Conversion.frameEntry h (globalChart z) a w y).2
  rw [← hw,inv_pow,inv_inv] at hm
  have hr : Λ ^ (((4+a : ℕ) : ℝ)/2) = √(Λ ^ (4+a)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul h₀.le]
    congr 1
    ring
  have hl : 0 ≤ h.WLength a (z.symm y) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hl,hr]
  refine (Real.sqrt_le_sqrt hm).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (length_le_sum _) (Real.sqrt_nonneg _)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The norm of an ambient jet on the leaf in terms of its components in the global chart. -/
theorem jet_bound (hΛ : 1 ≤ Λ)
    (hz : Comparable (GlobalChart.metric (inducedField I J j g) z) Λ) {a : ℕ} (ha : a ≤ 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : eLpNorm (h.WLength a) p (volumeMeasure h.spatial) ≤
      ENNReal.ofReal (Λ^(4:ℝ)) *
        ∑ w, eLpNorm (Conversion.frameEntry h (globalChart z) a w) p volume := by
  have h₀ := zero_lt_one.trans_le hΛ
  have h₁ := (CoordinateDensity.eLpNorm_le h.spatial z.symm (EuclideanSpace.basisFun (Fin 3) ℝ)
    hΛ hz (h.WLength a) p)
  have h₂ := norm_le_sum (f := h.WLength a ∘ z.symm)
    (C := Λ ^ (((4+a : ℕ) : ℝ)/2)) (fun w => (contDiffOn_univ.mp
      (Conversion.frameEntry_smooth h a w (globalChart_atlas z))).continuous) (fun y => by
        rw [Function.comp_apply,abs_of_nonneg (show 0 ≤ h.WLength a (z.symm y) from
          Real.sqrt_nonneg _)]
        exact jet_length h z hΛ hz a y) hp
  refine h₁.trans ((mul_le_mul_right h₂ _).trans ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← Real.rpow_add h₀]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [add_comm,Nat.cast_ofNat]
  exact power_le hΛ (by omega) hp

end Ambient

end Curvature.Terminal.WindowBounds
