import Curvature.Geometry.Temporal.Interior.Model
import Curvature.Initial.ConnectionTrace.Array
import Curvature.Introduction.Development.EndCurvature.Coordinates
import Curvature.Measure.MetricWeights
import Curvature.Strategy.Schematic
import Curvature.Terminal.Budget.Products
import Curvature.Terminal.Conversion.Entries

/-!
# Intrinsic orders from a bounded low coordinate size

Proposition `st:a2-reference-data:budget`. In the identity chart the
components of all intrinsic derivatives are homogeneous expansions in the
derivatives of the metric and the second form. The product bounds for one
scale hold on the whole space. The comparison `e/2 ≤ g ≤ 2e` then gives
the geometric norms with constants depending on the order alone.
-/

open Filter MeasureTheory Metric Set IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Harmonic (X metricMatrix)
open Harmonic.ExteriorChart.Orders (Box covariant covariant_expansion secondBase second_expansion)
open Calculus.IntrinsicPolynomials (ricciEntry ricci_expansion)
open Calculus.ProductDerivative (Data)
open Tensor.WeightedContractions (Factor)

local notation "S₃" => 𝓘(ℝ,X)

namespace Budget

theorem chart_mem : OpenPartialHomeomorph.refl X ∈ maximalAtlas S₃ ∞ X :=
  chart_mem_maximalAtlas 0

theorem matrix_refl (B : BilinearField S₃ X) :
    metricMatrix (OpenPartialHomeomorph.refl X) B = components B := by
  funext y
  ext i j
  exact DFunLike.congr_fun (DFunLike.congr_fun
    (congrFun (_root_.Curvature.Temporal.Interior.coefficients_refl (E := X) fun y => B y) y) _) _

theorem basis_refl (x : X) :
    Atlas.coordinateBasis chart_mem (mem_univ x) Initial.basis = Initial.basis := by
  refine Module.Basis.eq_of_apply_eq fun j => ?_
  rw [Atlas.coordinateBasis_apply,Atlas.differential_symm_apply]
  change mfderiv S₃ S₃ (id : X → X) x (Initial.basis j) = _
  rw [mfderiv_id]
  rfl

theorem cartesian_le {q : ℕ} (T : Tensor X 0 q) :
    ‖MetricWeights.cartesian (fun _ : Unit => T)‖ ≤
      ∑ A : Fin q → Fin 3, |Tensor.components Initial.basis 0 q T (Fin.elim0,A)| := by
  rw [MetricWeights.cartesian,Real.norm_of_nonneg (Real.sqrt_nonneg _),Fintype.sum_unique,
    Real.sqrt_sq (norm_nonneg _)]
  let e : (Fin 0 → Fin 3) × (Fin q → Fin 3) ≃ (Fin q → Fin 3) := Equiv.uniqueProd _ _
  rw [← e.sum_comp]
  refine le_of_eq_of_le ?_ (Strategy.norm_le_sum fun i =>
    Tensor.components Initial.basis 0 q T (Fin.elim0,e i))
  rw [EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [Real.norm_eq_abs,sq_abs]
  refine congrArg (fun i => Tensor.components Initial.basis 0 q T i ^ 2) ?_
  exact Prod.ext (Subsingleton.elim _ _) rfl

variable {g k : BilinearField S₃ X} (hg : IsRiemannian S₃ g)
include hg

theorem cartesian_data (hk : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField k) univ) :
    Data univ (components g) (components k) := by
  have h := Development.EndCurvature.chart_data hg chart_mem hk
  rwa [matrix_refl,matrix_refl] at h

theorem inverse_box (hc : MetricWeights.Comparable g 2) (x : X) : Box (components g) x 2 := by
  intro i j
  have he : MetricWeights.matrix g x = components g x := by
    ext a b
    simp only [MetricWeights.matrix,Chart.gram_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl
  have h := (MetricWeights.matrix_bounds hg one_le_two hc x).2.2.2
  rw [he] at h
  exact (Initial.ConnectionTrace.matrix_entry _ i j).trans h

/-- The geometric norm of a covariant tensor from its Cartesian entries. -/
theorem tensor_size (hc : MetricWeights.Comparable g 2) {q : ℕ} (F : Tensor.Field X X 0 q)
    {u : (Fin q → Fin 3) → X → ℝ} (hu : ∀ A, Continuous (u A))
    (he : ∀ x A, Tensor.components Initial.basis 0 q (F x) (Fin.elim0,A) = u A x)
    {C : (Fin q → Fin 3) → ℝ≥0∞} (h : ∀ A, eLpNorm (u A) 2 volume ≤ C A) :
    hg.tensorL2 F ≤ ENNReal.ofReal (2 ^ ((q:ℝ)/2 + 3/4)) * ∑ A, C A := by
  have hx := (MetricWeights.extended hg one_le_two hc (fun x (_ : Unit) => F x) 2).2
  have e₁ : (((0+q : ℕ) : ℝ))/2 + 3/(2*(2:ℝ≥0∞).toReal) = (q:ℝ)/2 + 3/4 := by
    rw [Nat.zero_add]
    norm_num
  have e₂ (x : X) : MetricWeights.length hg x (fun _ : Unit => F x) = hg.tensorNorm (F x) := by
    rw [MetricWeights.length,Fintype.sum_unique]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  rw [e₁] at hx
  simp only [e₂,← MetricWeights.volume_eq hg] at hx
  refine hx.trans (mul_le_mul_right ?_ _)
  have hp (x : X) : ‖MetricWeights.cartesian (fun _ : Unit => F x)‖ ≤
      ‖(∑ A, fun x => |u A x|) x‖ := by
    refine (cartesian_le (F x)).trans (le_of_eq ?_)
    rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact Finset.sum_congr rfl fun A _ => congrArg _ (he x A)
  refine (eLpNorm_mono hp).trans ((eLpNorm_sum_le
    (fun A _ => (hu A).abs.aestronglyMeasurable) one_le_two).trans ?_)
  exact Finset.sum_le_sum fun A _ => (eLpNorm_norm (u A)).trans_le (h A)

omit hg in
private theorem recast {w w' d : ℕ} {u : Calculus.ProductDerivative.Expression}
    (h : Calculus.ProductDerivative.HasExpansion w d u) (e : w = w') :
    Calculus.ProductDerivative.HasExpansion w' d u := e ▸ h

end Budget

open Budget

/-- **Proposition** `st:a2-reference-data:budget`. The constant depends on `m` and `B` alone. -/
theorem budget (m : ℕ) {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {g k : BilinearField 𝓘(ℝ,X) X} (hg : IsRiemannian 𝓘(ℝ,X) g)
      (hk : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField k) univ),
      MetricWeights.Comparable g 2 → coordinateSize g k 0 ≤ ENNReal.ofReal B →
      coordinateSize g k m < ⊤ →
        hg.intrinsicSize hk.coarea m ≤ ENNReal.ofReal C * coordinateSize g k m ∧
          ENNReal.ofReal C * coordinateSize g k m < ⊤ := by
  have h₁ (a : ℕ) (ha : a ≤ m) (A : Fin (2+a) → Fin 3) :=
    expansion_size hB ha (recast (covariant_expansion ricci_expansion a A) (Nat.add_comm 2 a))
  have h₂ (a : ℕ) (ha : a ≤ m) (A : Fin (2+(a+1)) → Fin 3) :=
    expansion_size hB ha (recast (covariant_expansion second_expansion (a+1) A)
      (show 1+(a+1) = a+2 by omega))
  choose! C₁ hC₁ H₁ using h₁
  choose! C₂ hC₂ H₂ using h₂
  let c (a : ℕ) : ℝ := 2 ^ (((2+a : ℕ):ℝ)/2 + 3/4) * ∑ A, C₁ a A +
    2 ^ (((2+(a+1) : ℕ):ℝ)/2 + 3/4) * ∑ A, C₂ a A
  refine ⟨max 1 (∑ a ∈ Finset.range (m+1), c a),le_max_left _ _,?_⟩
  intro g k hg hk hc h₀ hf
  refine ⟨?_,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf⟩
  have hD := cartesian_data hg hk
  have hb := inverse_box hg hc
  have hcont {w d : ℕ} {u : Calculus.ProductDerivative.Expression}
      (hu : Calculus.ProductDerivative.HasExpansion w d u) :
      Continuous (u (components g) (components k)) :=
    continuousOn_univ.mp (hu.smooth hD).continuousOn
  have hterm (a : ℕ) (ha : a ≤ m) :
      hg.intrinsicTerm hk.coarea a ≤ ENNReal.ofReal (c a) * coordinateSize g k m := by
    have e₁ := tensor_size hg hc (hg.ricciJetTensor a)
      (u := fun A => covariant ricciEntry a A (components g) (components k))
      (fun A => hcont (covariant_expansion ricci_expansion a A)) (fun x A => by
        have h := Conversion.entry_apply hg chart_mem hk (mem_univ x) (Factor.R a) A
        rw [basis_refl,matrix_refl,matrix_refl] at h
        exact h) (fun A => H₁ a ha A hD hb h₀ hf)
    have e₂ := tensor_size hg hc (hg.covJets hk.coarea (a+1))
      (u := fun A => covariant secondBase (a+1) A (components g) (components k))
      (fun A => hcont (covariant_expansion second_expansion (a+1) A)) (fun x A => by
        have h := Conversion.entry_apply hg chart_mem hk (mem_univ x) (Factor.J a) A
        rw [basis_refl,matrix_refl,matrix_refl] at h
        exact h) (fun A => H₂ a ha A hD hb h₀ hf)
    have s₁ : 0 ≤ ∑ A, C₁ a A := Finset.sum_nonneg fun A _ => hC₁ a ha A
    have s₂ : 0 ≤ ∑ A, C₂ a A := Finset.sum_nonneg fun A _ => hC₂ a ha A
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg fun A _ => hC₁ a ha A,← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)] at e₁
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg fun A _ => hC₂ a ha A,← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)] at e₂
    rw [IsRiemannian.intrinsicTerm,ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
    exact add_le_add e₁ e₂
  have hpos (a : ℕ) (ha : a ≤ m) : 0 ≤ c a :=
    add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun A _ => hC₁ a ha A))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun A _ => hC₂ a ha A))
  have hr {a : ℕ} (ha : a ∈ Finset.range (m+1)) : a ≤ m :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  calc hg.intrinsicSize hk.coarea m
      ≤ ∑ a ∈ Finset.range (m+1), ENNReal.ofReal (c a) * coordinateSize g k m :=
        Finset.sum_le_sum fun a ha => hterm a (hr ha)
    _ = ENNReal.ofReal (∑ a ∈ Finset.range (m+1), c a) * coordinateSize g k m := by
        rw [← Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg fun a ha => hpos a (hr ha)]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

end Curvature.Terminal
