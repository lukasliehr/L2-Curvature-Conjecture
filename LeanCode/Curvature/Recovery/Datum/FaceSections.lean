import Curvature.ProductSlab.Screen
import Curvature.Recovery.Datum.FaceProducts
import Curvature.Recovery.Lists.Operations

/-!
# Section derivatives on a null face

The section gradient `∇_P f` has the components `d_i f - ⟨N,e_i⟩ N f` in the adapted frame, so its
length is the length of a smooth array which is linear in `f` and at most as long as `df`. The
pointwise estimate `st:fm156-1:screen` for `∇_P (Tφ)` is stated for these arrays with the full
lengths of the matrices `A` and `A₀`.
-/

open Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Atoms (connection spatialConnectionSq)
open Connection (Mat Setting lower squares squares_lower upperSquares)
open DivCurl (arrayNorm arrayNorm_nonneg)

section Matrices

theorem upperSquares_le (A : Mat) : upperSquares (lower A) ≤ squares A := by
  rw [squares_lower]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl,sq_nonneg _]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (p : M)

theorem temporal_length : √(upperSquares (connection C 0 p)) ≤ arrayNorm (temporalField C p) := by
  refine Real.sqrt_le_sqrt ((upperSquares_le _).trans_eq ?_)
  rw [Fintype.sum_prod_type,Fintype.sum_unique,Fintype.sum_prod_type]
  rfl

theorem spatial_length : √(spatialConnectionSq C p) ≤ arrayNorm (spatialField C p) := by
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ => upperSquares_le _).trans_eq ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem acceleration_length : √(C.normSqA p) ≤ arrayNorm (temporalField C p) := by
  refine le_trans (Real.sqrt_le_sqrt ?_) (temporal_length C p)
  rw [ProductSlab.temporalConnectionSq_split]
  exact le_add_of_nonneg_right (ProductSlab.upperSum_nonneg _)

end Matrices

section Null

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] {g : BilinearField I M}
  {J : Time.Domain} {t u : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
  [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} {κ : Type*}
  (C : Setting I g t) (h : Coarea.NullSetting (V := V) I g J t P j u)

/-- The components `d_i f - ⟨N,e_i⟩ N f` of the section gradients of the entries `f` of `U`. -/
def screenArray (U : M → κ → ℝ) (p : M) (a : Fin 3 × κ) : ℝ :=
  C.d (fun q => U q a.2) p a.1 -
    g p (h.N p) (C.e a.1.succ p) * mvfderiv I (fun q => U q a.2) p (h.N p)

/-- The derivatives of the entries of `U` along the generator. -/
def rayArray (U : M → κ → ℝ) (p : M) (b : κ) : ℝ := mvfderiv I (fun q => U q b) p (h.L p)

variable {U W : M → κ → ℝ}

theorem screenArray_smooth (hU : SmoothArray I U) : SmoothArray I (screenArray C h U) := fun a =>
  ((hU a.2).directional (C.smooth a.1.succ)).sub
    ((h.metric.toSmoothMetric.smooth_pair h.smooth_N (C.smooth a.1.succ)).mul
      ((hU a.2).directional h.smooth_N))

theorem rayArray_smooth (hU : SmoothArray I U) : SmoothArray I (rayArray h U) := fun b =>
  (hU b).directional h.smooth_L

theorem screenArray_add (hU : SmoothArray I U) (hW : SmoothArray I W) (p : M) :
    screenArray C h (U + W) p = screenArray C h U p + screenArray C h W p := by
  funext a
  have hd (v : TangentSpace I p) : mvfderiv I (fun q => (U + W) q a.2) p v =
      mvfderiv I (fun q => U q a.2) p v + mvfderiv I (fun q => W q a.2) p v :=
    congrArg (· v) (mvfderiv_add (hU a.2).mdifferentiable.mdifferentiableAt
      (hW a.2).mdifferentiable.mdifferentiableAt)
  simp only [screenArray,Setting.d,Connection.D,Pi.add_apply (screenArray C h U p),hd]
  ring

theorem screenArray_sub (hU : SmoothArray I U) (hW : SmoothArray I W) (p : M) :
    screenArray C h (U - W) p = screenArray C h U p - screenArray C h W p := by
  funext a
  have hd (v : TangentSpace I p) : mvfderiv I (fun q => (U - W) q a.2) p v =
      mvfderiv I (fun q => U q a.2) p v - mvfderiv I (fun q => W q a.2) p v :=
    congrArg (· v) (mvfderiv_sub (hU a.2).mdifferentiable.mdifferentiableAt
      (hW a.2).mdifferentiable.mdifferentiableAt)
  simp only [screenArray,Setting.d,Connection.D,Pi.sub_apply (screenArray C h U p),hd]
  ring

private theorem normal_time (p : M) : g p (C.e 0 p) (h.N p) = 0 := by
  rw [C.e_zero]
  exact h.N_perp p

/-- The square length of the section gradient. -/
theorem screen_square (f : M → ℝ) (p : M) : g p (h.angular f p) (h.angular f p) =
    ∑ i, (C.d f p i - g p (h.N p) (C.e i.succ p) * mvfderiv I f p (h.N p)) ^ 2 := by
  have hT := normal_time C h p
  have hZ : g p (C.e 0 p) (h.angular f p) = 0 :=
    (ProductSlab.screen_properties C hT (h.N_unit p) f).1
  have hG (v : TangentSpace I p) (hv : g p (C.e 0 p) v = 0) :
      g p (Coarea.sliceGradient I g t f p) v = mvfderiv I f p v :=
    Atoms.spatial_pair C.metric.toSmoothMetric f p v (by rwa [← C.e_zero])
  rw [ProductSlab.frame_square C hZ]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  have hi : g p (C.e 0 p) (C.e i.succ p) = 0 := 
    (C.orthonormal p 0 i.succ).trans (by simp [(Fin.succ_ne_zero i).symm])
  rw [Coarea.NullSetting.angular,map_sub (g p),sub_apply,map_smul (g p),smul_apply,hG _ hT,hG _ hi,
    smul_eq_mul,mul_comm]
  rfl

variable [Fintype κ]

/-- The length of the section gradient of an array. -/
theorem screen_length (U : M → κ → ℝ) (p : M) : (arrayNorm fun b =>
    √(g p (h.angular (fun q => U q b) p) (h.angular (fun q => U q b) p))) =
      arrayNorm (screenArray C h U p) := by
  refine congrArg Real.sqrt ?_
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := screen_square C h (fun q => U q b) p
  exact (Real.sq_sqrt (hb.symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hb

/-- `|∇_P U| ≤ |dU|` -/
theorem screen_le_grad (U : M → κ → ℝ) (p : M) :
    arrayNorm (screenArray C h U p) ≤ arrayNorm (grad C U p) := by
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun b _ => ?_
  have hT := normal_time C h p
  have h₁ : ∑ i : Fin 3, g p (h.N p) (C.e i.succ p) ^ 2 = 1 :=
    (ProductSlab.frame_square C hT).symm.trans (h.N_unit p)
  have h₂ : mvfderiv I (fun q => U q b) p (h.N p) =
      ∑ i : Fin 3, g p (h.N p) (C.e i.succ p) * C.d (fun q => U q b) p i :=
    ProductSlab.frame_apply C hT _
  have h₃ : ∑ i, screenArray C h U p (i,b) ^ 2 = ∑ i, C.d (fun q => U q b) p i ^ 2 -
      mvfderiv I (fun q => U q b) p (h.N p) ^ 2 := by
    simp only [screenArray,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_pow,
      ← Finset.sum_mul,h₁]
    have h₄ : ∑ i : Fin 3, 2 * C.d (fun q => U q b) p i * (g p (h.N p) (C.e i.succ p) *
        mvfderiv I (fun q => U q b) p (h.N p)) =
          2 * mvfderiv I (fun q => U q b) p (h.N p) * mvfderiv I (fun q => U q b) p (h.N p) := by
      conv_rhs => rw [mul_assoc,mul_comm,mul_assoc]
      nth_rw 2 [h₂]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h₄]
    ring
  rw [h₃]
  exact sub_le_self _ (sq_nonneg _)

theorem screen_sub_le (hU : SmoothArray I U) (hW : SmoothArray I W) (p : M) :
    arrayNorm (screenArray C h (U - W) p) ≤
      arrayNorm (screenArray C h U p) + arrayNorm (screenArray C h W p) := by
  rw [screenArray_sub C h hU hW,sub_eq_add_neg]
  refine (DivCurl.arrayNorm_add _ _).trans_eq
    (congrArg (arrayNorm (screenArray C h U p) + ·) ?_)
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ => neg_sq _)

theorem screen_add_le (hU : SmoothArray I U) (hW : SmoothArray I W) (p : M) :
    arrayNorm (screenArray C h (U + W) p) ≤
      arrayNorm (screenArray C h U p) + arrayNorm (screenArray C h W p) := by
  rw [screenArray_add C h hU hW]
  exact DivCurl.arrayNorm_add _ _

omit [Fintype κ] in
/-- The section gradient of a finite sum. -/
theorem screenArray_sum {n : Type*} [Fintype n] (c : n → ℝ) {f : n → M → ℝ}
    (hf : ∀ k, SmoothScalar I (f k)) (p : M) (a : Fin 3 × Unit) :
    screenArray C h (single (∑ k, c k • f k)) p a =
      ∑ k, c k * screenArray C h (single (f k)) p a := by
  have hd (X : ∀ q : M, TangentSpace I q) :
      Connection.D I X (∑ k, c k • f k) p = ∑ k, c k * Connection.D I X (f k) p := by
    rw [action_sum c hf,Finset.sum_apply]
    rfl
  change Connection.D I (C.e a.1.succ) (∑ k, c k • f k) p - g p (h.N p) (C.e a.1.succ p) *
    Connection.D I h.N (∑ k, c k • f k) p = _
  rw [hd,hd,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = c k * (Connection.D I (C.e a.1.succ) (f k) p - g p (h.N p) (C.e a.1.succ p) *
    Connection.D I h.N (f k) p)
  ring

private theorem unit_sum (f : Fin 3 × Unit → ℝ) : ∑ a, f a = ∑ i, f (i,()) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_unique _

/-- **Lemma** `st:fm156-1:screen` with the full lengths of `A` and `A₀`. -/
theorem screen_time {φ : M → ℝ} (hφ : SmoothScalar I φ) (p : M) :
    arrayNorm (screenArray C h (single (C.T φ)) p) ≤
      arrayNorm (rayArray h (grad C (single φ)) p) +
      arrayNorm (screenArray C h (grad C (single φ)) p) +
      arrayNorm (temporalField C p) * |C.T φ p| +
      (3 * arrayNorm (spatialField C p) + arrayNorm (temporalField C p)) *
        arrayNorm (grad C (single φ) p) := by
  have h₀ := ProductSlab.screen_phase C hφ h p
  have h₁ : arrayNorm (screenArray C h (single (C.T φ)) p) = h.angularLength (C.T φ) p := by
    rw [← screen_length C h]
    exact (single_length (h.angularLength (C.T φ)) p).trans (abs_of_nonneg (Real.sqrt_nonneg _))
  have h₂ : √(∑ i, mvfderiv I (fun q => C.d φ q i) p (h.L p) ^ 2) =
      arrayNorm (rayArray h (grad C (single φ)) p) :=
    congrArg Real.sqrt (unit_sum fun a => rayArray h (grad C (single φ)) p a ^ 2).symm
  have h₃ : √(∑ i, h.angularLength (fun q => C.d φ q i) p ^ 2) =
      arrayNorm (screenArray C h (grad C (single φ)) p) := by
    rw [← screen_length C h]
    exact congrArg Real.sqrt (unit_sum fun a =>
      h.angularLength (fun q => grad C (single φ) q a) p ^ 2).symm
  have h₄ : √(Atoms.arraySq (C.d φ p)) = arrayNorm (grad C (single φ) p) :=
    congrArg Real.sqrt (unit_sum fun a => grad C (single φ) p a ^ 2).symm
  rw [h₁]
  rw [h₂,h₃,h₄] at h₀
  refine h₀.trans ?_
  gcongr
  · exact acceleration_length C p
  · exact arrayNorm_nonneg _
  · exact spatial_length C p
  · exact temporal_length C p

end Null

end Curvature.Recovery
