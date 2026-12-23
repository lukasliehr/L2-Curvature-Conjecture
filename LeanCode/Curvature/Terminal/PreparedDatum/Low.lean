import Curvature.DivCurl.SpatialBounds
import Curvature.DivCurl.Weyl
import Curvature.Terminal.PreparedDatum.Fields

/-!
# The intrinsic sizes of a prepared input

Lemma 131.21, `st:fd198-2:datum`, the intrinsic part. In dimension three the curvature is the model
tensor of its Ricci tensor, so `|Riem| ≤ 10|Ric|` in every orthonormal frame. The value term of `k₀`
has no weight. With the intrinsic budget at order zero this bounds the low sizes by `C_D d` for
`d ≤ 1` with one absolute constant, and the budget at order q gives `P_q < ∞`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Extension.DatumNorms (bufferSize datumSize)
open Harmonic (X)
open Initial.Annulus (Parameters)

local notation "S₃" => 𝓘(ℝ,X)

/-- The intrinsic sizes depend on the topology alone, through its Borel sets. -/
theorem size_borel {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y] [IsManifold S₃ ∞ Y]
    [m : MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {a b : BilinearField S₃ Y} (ha : IsRiemannian S₃ a)
    (hb : Coarea.RegularTensor S₃ Initial.basis ∞ (Tensor.ofFormField b)) (n : ℕ) :
    ha.intrinsicSize hb n =
      (letI : MeasurableSpace Y := borel Y
       letI : BorelSpace Y := ⟨rfl⟩
       ha.intrinsicSize hb n) := by
  have he : m = borel Y := BorelSpace.measurable_eq
  subst m
  rfl

/-- The components of a form field in any basis of the tangent space. -/
theorem form_components {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y] [IsManifold S₃ ∞ Y]
    (k : BilinearField S₃ Y) (y : Y) (b : Basis (Fin 3) ℝ (TangentSpace S₃ y))
    (B : Fin 2 → Fin 3) :
    Tensor.components b 0 2 (Tensor.ofFormField k y) (Fin.elim0,B) = k y (b (B 0)) (b (B 1)) := by
  letI := tangent_finite S₃ y
  rw [Tensor.components_eq_evaluate,Tensor.ofFormField,Tensor.ofBilinear_apply]
  rfl

section Curvature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S₃ ∞ M]
    {g : BilinearField S₃ M} (hg : IsRiemannian S₃ g)
include hg

/-- The curvature of a three-dimensional metric is bounded by its Ricci tensor. -/
theorem riemann_le_ricci (p : M) :
    hg.tensorNorm (hg.curvatureTensor p) ≤ 10 * hg.tensorNorm (hg.ricciJetTensor 0 p) := by
  letI := tangent_finite S₃ p
  have hd : finrank ℝ X = 3 := finrank_euclideanSpace_fin
  obtain ⟨b⟩ := DivCurl.frame_nonempty hg hd p
  have h₁ : hg.tensorNorm (hg.curvatureTensor p) =
      DivCurl.spatialNorm (DivCurl.curvature hg b) := by
    rw [DivCurl.tensorNorm_components hg b hg.curvatureTensor,DivCurl.arrayNorm,
      Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
    simp only [DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
    unfold DivCurl.spatialNorm
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
    rw [Tensor.components_eq_evaluate,SmoothMetric.curvatureTensor_apply]
    rfl
  have h₂ : hg.tensorNorm (hg.ricciJetTensor 0 p) =
      DivCurl.blockNorm (DivCurl.ricci hg b) := by
    rw [DivCurl.tensorNorm_components hg b (hg.ricciJetTensor 0),DivCurl.arrayNorm,
      Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
    simp only [Nat.add_zero,DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
    unfold DivCurl.blockNorm
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,SmoothMetric.ricciJetTensor,
      LinearEquiv.apply_symm_apply]
    have he : (b.val ∘ (Fin.cons i (Fin.cons j (Fin.elim0 : Fin 0 → Fin 3)) : Fin 2 → Fin 3)) =
        ![b.val i,b.val j] := by
      funext a
      fin_cases a <;> rfl
    exact congrArg (fun v => (hg.ricciJet 0 p v)^2) he
  rw [h₁,h₂,DivCurl.curvature_model hg hd b]
  exact DivCurl.spatial_model_bound _

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The same bound in `L²` with the Riemannian volume. -/
theorem riemann_size : hg.tensorL2 hg.curvatureTensor ≤
    ENNReal.ofReal 10 * hg.tensorL2 (hg.ricciJetTensor 0) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun p => ?_) 2
  have h (T : ℝ) (hT : 0 ≤ T) : ‖T‖ = T := Real.norm_of_nonneg hT
  rw [h (hg.tensorNorm (hg.curvatureTensor p)) (Real.sqrt_nonneg _),
    h (hg.tensorNorm (hg.ricciJetTensor 0 p)) (Real.sqrt_nonneg _)]
  exact riemann_le_ricci hg p

end Curvature

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace PreparedInput

section

variable {P : InputChoices p} (D : PreparedInput P)

/-- The entries of `k₀` have length at most `d` in `L²(dx)`. -/
theorem second_entry_le (a b : Fin 3) :
    eLpNorm (fun x => D.k₀ x a b) 2 volume ≤ ENNReal.ofReal D.d := by
  have h₀ : eLpNorm D.k₀ 2 volume ≤ D.weightedSize 0 := by
    rw [D.weightedSize_eq]
    refine le_trans ?_ (le_add_self (a := bufferSize D.k₀ 1 (-3/2)))
    let α : Weighted.JetIndex 1 := ⟨0,Weighted.mem_indices.mpr (by simp [Weighted.degree])⟩
    refine le_of_eq_of_le ?_ (Finset.single_le_sum
      (f := fun α : Weighted.JetIndex 1 => Extension.DatumNorms.part Extension.DatumNorms.base
        (-3/2) D.k₀ α.val) (fun _ _ => zero_le) (Finset.mem_univ α))
    refine congrArg (fun f : X → Matrix (Fin 3) (Fin 3) ℝ => eLpNorm f 2 volume) ?_
    funext x
    have he : ((Weighted.degree α.val : ℝ) - (-3/2) - 3/2) = 0 := by
      norm_num [α,Weighted.degree]
    rw [he,Real.rpow_zero,one_smul]
    simp [Extension.DatumNorms.partialOf,α]
  rw [D.ofReal_d]
  refine (eLpNorm_mono fun x => ?_).trans h₀
  rw [Real.norm_eq_abs]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs,frobenius_norm_sq]
  exact (Finset.single_le_sum (f := fun l => D.k₀ x a l ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun m => ∑ l, D.k₀ x m l ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))

/-- The physical second form in `L²` with the metric contractions and volume. -/
theorem second_size : D.space.metric.tensorL2 (Tensor.ofFormField D.second) ≤
    ENNReal.ofReal (2 ^ ((7:ℝ)/4) * 9 * D.d) := by
  have hk := D.fields.1.2.1
  have h := Budget.tensor_size D.space.metric D.comparable (Tensor.ofFormField D.second)
    (u := fun B x => D.k₀ x (B 0) (B 1))
    (fun B => (((RicciCoordinates.coord (B 0) (B 1)).contDiff (n := ∞)).comp hk).continuous)
    (fun x B => by
      rw [← D.components_eq.2]
      have hb (i : Fin 3) : Initial.basis i = Sobolev.axis i := by
        simp only [Initial.basis,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
        rfl
      exact (form_components D.second x Initial.basis B).trans
        (congrArg₂ (fun v w : X => D.second x v w) (hb _) (hb _)))
    (C := fun _ => ENNReal.ofReal D.d) fun B => D.second_entry_le _ _
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  norm_num
  ring_nf

/-- **`P_q < ∞` for every q.** -/
theorem intrinsic_finite (q : ℕ) : D.space.datum.P q < ⊤ := by
  have hB : (1:ℝ) ≤ max 1 (√2 * D.d) := le_max_left _ _
  obtain ⟨C,-,h⟩ := budget q hB
  have h₀ : Budget.coordinateSize D.metric D.second 0 ≤ ENNReal.ofReal (max 1 (√2 * D.d)) := by
    refine (D.coordinateSize_le 0).1.trans ?_
    rw [← D.ofReal_d,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hh := h D.space.metric D.space.datum.k_regular D.comparable h₀ (D.coordinateSize_le q).2
  have he : D.space.datum.P q =
      D.space.metric.intrinsicSize D.space.datum.k_regular.coarea q :=
    (size_borel D.space.metric D.space.datum.k_regular.coarea q).symm
  rw [he]
  exact hh.1.trans_lt hh.2

end

/-- **The low intrinsic sizes.** There is one absolute constant for all choices and all prepared
inputs with `d ≤ 1`. -/
theorem low_sizes : ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : Extension.Classical.Choices}
    {A : Extension.Classical.Setup c} {p : Parameters A} {P : InputChoices p}
    (D : PreparedInput P), D.d ≤ 1 →
      D.space.metric.tensorL2 D.space.metric.curvatureTensor +
        D.space.metric.tensorL2 (Tensor.ofFormField D.second) +
        D.space.metric.tensorL2 (Tensor.covariantDerivative Initial.basis
          D.space.metric.toSmoothMetric (Tensor.ofFormField D.second)) ≤
        ENNReal.ofReal (C * D.d) := by
  obtain ⟨C,hC,h⟩ := budget 0 (one_le_two (α := ℝ))
  refine ⟨2 ^ ((7:ℝ)/4) * 9 + 10 * (C * √2),?_,?_⟩
  · have h₁ : (1:ℝ) ≤ 2 ^ ((7:ℝ)/4) := Real.one_le_rpow one_le_two (by norm_num)
    have h₂ : 0 ≤ C * √2 := by positivity
    linarith
  intro c A p P D hd
  have h₂ : √2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  have h₀ : Budget.coordinateSize D.metric D.second 0 ≤ ENNReal.ofReal (√2 * D.d) := by
    refine (D.coordinateSize_le 0).1.trans_eq ?_
    rw [← D.ofReal_d,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hh := (h D.space.metric D.space.datum.k_regular D.comparable
    (h₀.trans (ENNReal.ofReal_le_ofReal (by nlinarith [D.d_nonneg,Real.sqrt_nonneg (2:ℝ)])))
    (D.coordinateSize_le 0).2).1.trans (mul_le_mul_right h₀ _)
  rw [IsRiemannian.intrinsicSize_zero,← ENNReal.ofReal_mul (zero_le_one.trans hC)] at hh
  have hr := riemann_size D.space.metric
  have hk := D.second_size
  set R := D.space.metric.tensorL2 (D.space.metric.ricciJetTensor 0)
  set K := D.space.metric.tensorL2 (Tensor.covariantDerivative Initial.basis
    D.space.metric.toSmoothMetric (Tensor.ofFormField D.second))
  have h₁₀ : ENNReal.ofReal 10 * R + K ≤ ENNReal.ofReal 10 * (R + K) := by
    rw [mul_add]
    refine add_le_add le_rfl (le_mul_of_one_le_left zero_le ?_)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc _ ≤ ENNReal.ofReal 10 * R + ENNReal.ofReal (2 ^ ((7:ℝ)/4) * 9 * D.d) + K :=
        add_le_add (add_le_add hr hk) le_rfl
    _ = ENNReal.ofReal (2 ^ ((7:ℝ)/4) * 9 * D.d) + (ENNReal.ofReal 10 * R + K) := by ring
    _ ≤ ENNReal.ofReal (2 ^ ((7:ℝ)/4) * 9 * D.d) +
        ENNReal.ofReal 10 * ENNReal.ofReal (C * (√2 * D.d)) :=
      add_le_add le_rfl (h₁₀.trans (mul_le_mul_right hh _))
    _ = _ := by
      have h₃ := D.d_nonneg
      have h₄ : 0 ≤ C := zero_le_one.trans hC
      rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end PreparedInput
end Curvature.Terminal
