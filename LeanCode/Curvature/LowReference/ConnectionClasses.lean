import Curvature.LowReference.Arrays

/-!
# Connection and curvature in the fixed frame

Lemma `st:fd180-8:connection`. In mixed entries

* `(A_i)^h_j = X_hᵀ g X_i^p (D_p X_j + Γ_p X_j)` with the leaf symbols lowered by g,
* `(A_i)^0_j = -X_iᵀ k X_j` and `a_i = n⁻¹ X_i^p D_p n`,
* `q = Xᵀ g (n⁻¹ Ẋ - g⁻¹ k X)` for the rotation block of `A₀`,

and the curvature entries are contractions of the entries in the basis `(T,∂_{x^i})` with
`diag(1,X)` in every slot. The first two lines and the curvature have one factor in `ℋ`, the time
rotation has the factors `Ẋ, k` in `𝒩`, and all the others are bounded.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Connection (lower sign)
open Coulomb (Mat₃)
open Coulomb.Window (product)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Sobolev (axis)
open Strategy.NormalGraph (curvatureArray metricArray mixedBasis secondArray)

/-! ### Coordinate sums -/

section Expansion

theorem axis_sum (v : X) : v = ∑ p, v p • axis p := by
  ext q
  simp [axis, Pi.single_apply]

theorem space_sum (v : X) : ((0:ℝ),v) = ∑ p, v p • ((0:ℝ),axis p) := by
  refine Prod.ext (by simp [Prod.fst_sum]) ?_
  rw [Prod.snd_sum]
  exact axis_sum v

variable {S : ℝ} (B : Framed S) {z : ChartPoint}

theorem direction_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}
    (hf : ChartSmooth (window 0 S) f) (hz : z ∈ window 0 S) (v : X) :
    fderivWithin ℝ f (slab S) z (0,v) = ∑ p, v p • spacePartial p f z := by
  rw [space_sum v, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, spacePartial_eq hf hz p]; rfl

/-- The pairing of the leaf metric in the Cartesian basis. -/
theorem metric_sum (z : ChartPoint) (u v : X) :
    B.g z u v = ∑ p, ∑ q, v q * metricArray B z.1 z.2 p q * u p := by
  conv_lhs => rw [axis_sum u, axis_sum v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  change _ = v q * B.g z (axis p) (axis q) * u p
  ring

/-- The spatial metric at a fixed time as a field of forms on the model space. -/
def sliceForm (t : ℝ) (x : X) : X →L[ℝ] X →L[ℝ] ℝ := B.g (t,x)

/-- The derivatives of the leaf metric in the Cartesian basis. -/
theorem metric_derivative (hz : z ∈ slab S) (u v w : X) :
    fderiv ℝ (sliceForm B z.1) z.2 u v w = ∑ p, ∑ q, ∑ r, u p * v q * w r *
      spacePartial p (fun y => metricArray B y.1 y.2 q r) z := by
  have hd (p q r : Fin 3) : spacePartial p (fun y => metricArray B y.1 y.2 q r) z =
      fderiv ℝ (sliceForm B z.1) z.2 (axis p) (axis q) (axis r) :=
    partial_linear B.smooth_g ((ContinuousLinearMap.apply ℝ ℝ (axis r)).comp
      (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (axis q))) hz p
  have h (L : X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) : L u v w =
      ∑ p, ∑ q, ∑ r, u p * v q * w r * L (axis p) (axis q) (axis r) := by
    conv_lhs => rw [axis_sum u, axis_sum v, axis_sum w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Fin.sum_univ_three]
    ring
  refine (h (fderiv ℝ (sliceForm B z.1) z.2)).trans ?_
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => by rw [hd]

theorem leaf_metricOn {t : ℝ} (ht : t ∈ Icc 0 S) : Chart.IsMetricOn (sliceForm B t) univ := by
  have h := (B.leaf_riemannian ht).toSmoothMetric.chart_metric
    (chart_mem_maximalAtlas (I := 𝓘(ℝ,X)) (n := ∞) (0:X))
  have he : Atlas.coefficients (chartAt X (0:X)) (B.leafMetric t) = sliceForm B t :=
    funext fun y => Optical.AngularGeometry.NormalSlab.coefficients_self (B.leafMetric t) 0 y
  rw [he] at h
  exact h

/-- The rotation entries by the coordinate derivative of the frame and the lowered symbols. -/
theorem rotation_formula (hz : z ∈ slab S) (l h i : Fin 3) :
    B.A l.succ z h.succ i.succ =
      B.g z (∑ p, (B.e l.succ z).2 p • spacePartial p (fun y => (B.e i.succ y).2) z)
          (B.e h.succ z).2 +
        1/2 * (fderiv ℝ (sliceForm B z.1) z.2 (B.e l.succ z).2 (B.e i.succ z).2 (B.e h.succ z).2 +
          fderiv ℝ (sliceForm B z.1) z.2 (B.e i.succ z).2 (B.e l.succ z).2 (B.e h.succ z).2 -
          fderiv ℝ (sliceForm B z.1) z.2 (B.e h.succ z).2 (B.e l.succ z).2 (B.e i.succ z).2) := by
  have hd : (fderivWithin ℝ (B.e i.succ) (slab S) z (B.e l.succ z)).2 =
      ∑ p, (B.e l.succ z).2 p • spacePartial p (fun y => (B.e i.succ y).2) z := by
    have hs : ChartSmooth (window 0 S) fun y => (B.e i.succ y).2 :=
      (smooth_iff B.length).mpr (B.e_snd_smooth i)
    rw [← direction_sum hs hz, ← B.e_succ hz l]
    have h₁ := (((B.e_smooth i.succ).differentiableOn (by simp) z hz).hasFDerivWithinAt).snd
    rw [h₁.fderivWithin (B.unique z hz)]
    rfl
  have hf : (fderivWithin ℝ (B.e i.succ) (slab S) z (B.e l.succ z)).2 +
      Chart.christoffel (sliceForm B z.1) z.2 (B.e l.succ z).2 (B.e i.succ z).2 =
        ∑ m : Fin 3, B.A l.succ z m.succ i.succ • (B.e m.succ z).2 := B.leaf_frame hz l i
  have h₁ := congrArg (fun v : X => B.g z v (B.e h.succ z).2) hf
  have h₂ : B.g z (Chart.christoffel (sliceForm B z.1) z.2 (B.e l.succ z).2 (B.e i.succ z).2)
      (B.e h.succ z).2 = _ :=
    (leaf_metricOn B hz.1).christoffel_lower (mem_univ z.2) (B.e l.succ z).2 (B.e i.succ z).2
      (B.e h.succ z).2
  have ho (m : Fin 3) : B.g z (B.e m.succ z).2 (B.e h.succ z).2 = if m = h then 1 else 0 :=
    B.spatial_ortho hz m h
  simp only [map_add, add_apply, h₂, hd] at h₁
  refine Eq.trans ?_ h₁.symm
  rw [map_sum, sum_apply]
  simp [ho]

/-- The curvature operator is linear in every slot. -/
theorem four_expand (z : ChartPoint) (m : Fin 4 → ChartPoint) (P : Fin 4 → Fin 4 → ℝ)
    (α β γ δ : Fin 4) :
    B.four z (∑ a, P a α • m a) (∑ a, P a β • m a) (∑ a, P a γ • m a) (∑ a, P a δ • m a) =
      ∑ a, ∑ b, ∑ c, ∑ d, P a α * P b β * P c γ * P d δ * B.four z (m a) (m b) (m c) (m d) := by
  have h₁ (c : Fin 4 → ℝ) (Y Z W : ChartPoint) : B.four z (∑ a, c a • m a) Y Z W =
      ∑ a, c a * B.four z (m a) Y Z W := by
    simp only [Optical.Lapse.Fields.four, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have h₂ (c : Fin 4 → ℝ) (Y Z W : ChartPoint) : B.four z Y (∑ a, c a • m a) Z W =
      ∑ a, c a * B.four z Y (m a) Z W := by
    simp only [Optical.Lapse.Fields.four, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have h₃ (c : Fin 4 → ℝ) (Y Z W : ChartPoint) : B.four z Y Z (∑ a, c a • m a) W =
      ∑ a, c a * B.four z Y Z (m a) W := by
    simp only [Optical.Lapse.Fields.four, map_sum, map_smul, smul_eq_mul]
  have h₄ (c : Fin 4 → ℝ) (Y Z W : ChartPoint) : B.four z Y Z W (∑ a, c a • m a) =
      ∑ a, c a * B.four z Y Z W (m a) := by
    simp only [Optical.Lapse.Fields.four, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  simp only [h₁, h₂, h₃, h₄, Finset.mul_sum, mul_assoc]

end Expansion

/-! ### The classes of the entries -/

namespace JetData

variable {S Λ : ℝ} (D : JetData S Λ)

/-- An entry of a matrix as a continuous functional. -/
def matrixEntry (p q : Fin 3) : Mat₃ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ p q)

theorem metric_entry (p q : Fin 3) :
    ClassB 0 S fun z => metricArray D.toFramed z.1 z.2 p q :=
  D.metric_class.linear (matrixEntry p q)

theorem frame_entry (p i : Fin 3) : ClassB 0 S fun z => (D.e i.succ z).2 p :=
  D.frame_class.linear (matrixEntry p i)

/-- The product of an `ℋ` field and a `𝒞` field in the leaf metric. -/
theorem pairing_class {U W : ChartPoint → X} (hU : ∀ p, ClassH 0 S fun z => U z p)
    (hW : ∀ q, ClassC 0 S fun z => W z q) : ClassH 0 S fun z => D.g z (U z) (W z) :=
  (ClassH.sum Finset.univ fun p _ => ClassH.sum Finset.univ fun q _ =>
    ClassH.mul ((hW q).mul (D.metric_entry p q).bounded) (hU p)).congr
      fun z _ => metric_sum D.toFramed z (U z) (W z)

/-- The derivative of the leaf metric on three `𝒞` fields. -/
theorem symbol_class {U V W : ChartPoint → X} (hU : ∀ p, ClassC 0 S fun z => U z p)
    (hV : ∀ p, ClassC 0 S fun z => V z p) (hW : ∀ q, ClassC 0 S fun z => W z q) :
    ClassH 0 S fun z => fderiv ℝ (sliceForm D.toFramed z.1) z.2 (U z) (V z) (W z) :=
  (ClassH.sum Finset.univ fun p _ => ClassH.sum Finset.univ fun q _ =>
    ClassH.sum Finset.univ fun r _ => ClassH.mul (((hU p).mul (hV q)).mul (hW r))
      ((D.metric_entry q r).partialH p)).congr
        fun z hz => metric_derivative D.toFramed hz (U z) (V z) (W z)

/-- The entries `(A_l)^h_i` of the leaf connection. -/
theorem rotation_entry (l h i : Fin 3) : ClassH 0 S fun z => D.A l.succ z h.succ i.succ := by
  have hX (i p : Fin 3) : ClassC 0 S fun z => (D.e i.succ z).2 p := (D.frame_entry p i).bounded
  have hs : ChartSmooth (window 0 S) fun y => (D.e i.succ y).2 :=
    (smooth_iff D.length).mpr (D.e_snd_smooth i)
  have h₁ (q : Fin 3) : ClassH 0 S fun z =>
      (∑ p, (D.e l.succ z).2 p • spacePartial p (fun y => (D.e i.succ y).2) z) q := by
    refine (ClassH.sum Finset.univ fun p _ => ClassH.mul (hX l p)
      ((D.frame_entry q i).partialH p)).congr fun z hz => ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => congrArg _
      (partial_linear hs (EuclideanSpace.proj q : X →L[ℝ] ℝ) hz p).symm
  refine ((D.pairing_class h₁ (hX h)).add (ClassH.mul (ClassC.const (1/2:ℝ))
    (((D.symbol_class (hX l) (hX i) (hX h)).add (D.symbol_class (hX i) (hX l) (hX h))).sub
      (D.symbol_class (hX h) (hX l) (hX i))))).congr fun z hz => ?_
  exact rotation_formula D.toFramed hz l h i

/-- The entries `k(e_i,e_j)` of the second form. -/
theorem second_entry (i j : Fin 3) : ClassH 0 S (D.kk i j) := by
  have hX : ClassC 0 S fun z => (frameArray D.toFramed z.1 z.2)ᵀ :=
    D.frame_class.bounded.linear
      (LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  refine ((ClassH.apply₂ product.flip D.frame_class.bounded (ClassH.apply₂ product hX
    D.second_class)).linear (matrixEntry i j)).congr fun z hz => ?_
  exact frame_second D.toFramed z.1 z.2 i j

theorem boost_zero {z : ChartPoint} (hz : z ∈ slab S) (a : Fin 4) : D.A a z 0 0 = 0 := by
  have h := D.Aform_skew hz (D.e a z) 0 0
  rw [Connection.sign_zero] at h
  change D.Aform z (D.e a z) 0 0 = 0
  linarith only [h]

theorem boost_symm {z : ChartPoint} (hz : z ∈ slab S) (a : Fin 4) (i : Fin 3) :
    D.A a z i.succ 0 = D.A a z 0 i.succ := by
  have h := D.Aform_skew hz (D.e a z) 0 i.succ
  rw [Connection.sign_zero, Connection.sign_succ] at h
  change D.Aform z (D.e a z) i.succ 0 = D.Aform z (D.e a z) 0 i.succ
  linarith only [h]

/-- The spatial connection matrices are in `ℋ`. -/
theorem connection_entry (a : Fin 3) (α β : Fin 4) : ClassH 0 S fun z => D.A a.succ z α β := by
  have hk (j : Fin 3) : ClassH 0 S fun z => D.A a.succ z 0 j.succ :=
    (D.second_entry a j).neg.congr fun z hz =>
      neg_eq_iff_eq_neg.mp (D.kk_eq hz a j).symm
  induction α using Fin.cases with
  | zero =>
    induction β using Fin.cases with
    | zero => exact ClassH.zero.congr fun z hz => D.boost_zero hz _
    | succ j => exact hk j
  | succ h =>
    induction β using Fin.cases with
    | zero => exact (hk h).congr fun z hz => D.boost_symm hz _ h
    | succ i => exact D.rotation_entry a h i

/-- The acceleration entries `a_i = n⁻¹ X_i^p D_p n` are in `ℋ`. -/
theorem acceleration_entry (i : Fin 3) : ClassH 0 S (D.aa i) := by
  refine (ClassH.mul D.reciprocal_class.bounded (ClassH.sum Finset.univ fun p _ =>
    ClassH.mul (D.frame_entry p i).bounded (D.lapse_class.partialH p))).congr fun z hz => ?_
  have h₁ := D.ds_lapse hz i
  have h₂ : D.ds D.n i z = ∑ p, (D.e i.succ z).2 p • spacePartial p D.n z := by
    rw [← direction_sum D.smooth_n hz, ← D.e_succ hz i]
    rfl
  have h₃ := D.lapse_ne hz
  change D.aa i z = (D.n z)⁻¹ * ∑ p, (D.e i.succ z).2 p • spacePartial p D.n z
  rw [← h₂, h₁, inv_mul_cancel_left₀ h₃]

/-- The rotation block `q = Xᵀ g (n⁻¹ Ẋ - g⁻¹ k X)` is in `𝒩`. -/
theorem time_rotation : ClassN 0 S D.rotation := by
  have hX : ClassB 0 S fun z => (frameArray D.toFramed z.1 z.2)ᵀ :=
    D.frame_class.linear
      (LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  have hG : ClassB 0 S fun z =>
      (frameArray D.toFramed z.1 z.2)ᵀ * metricArray D.toFramed z.1 z.2 :=
    ClassB.apply₂ product hX D.metric_class
  have h₁ : ClassN 0 S fun z => (D.n z)⁻¹ •
      timeDerivative 0 S (fun y => frameArray D.toFramed y.1 y.2) z :=
    ClassN.apply₂ (ContinuousLinearMap.lsmul ℝ ℝ) D.reciprocal_class D.velocity_class
  have h₂ : ClassN 0 S fun z => (metricArray D.toFramed z.1 z.2)⁻¹ *
      secondArray D.toFramed z.1 z.2 * frameArray D.toFramed z.1 z.2 :=
    ClassN.apply₂ product.flip D.frame_class (ClassN.apply₂ product D.inverse_class
      (D.second_class.toN D.length))
  refine (ClassN.apply₂ product hG (h₁.sub h₂)).congr fun z hz => ?_
  have ho : (frameArray D.toFramed z.1 z.2)ᵀ * metricArray D.toFramed z.1 z.2 *
      frameArray D.toFramed z.1 z.2 = 1 := by
    ext i j
    have h := D.spatial_ortho hz i j
    rw [show D.g z (D.frame z i.succ).2 (D.frame z j.succ).2 = _ from
      metric_sum D.toFramed z _ _] at h
    rw [Matrix.one_apply, ← h, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    change (D.e i.succ z).2 p * metricArray D.toFramed z.1 z.2 p q * (D.e j.succ z).2 q =
      (D.e j.succ z).2 q * metricArray D.toFramed z.1 z.2 p q * (D.e i.succ z).2 p
    ring
  change D.rotation z = (frameArray D.toFramed z.1 z.2)ᵀ * metricArray D.toFramed z.1 z.2 * (_ - _)
  rw [D.global_coefficients.2.2.2 z hz, ← mul_assoc, ho, one_mul]

/-- The matrix `A₀` is in `𝒩`. -/
theorem temporal_entry (α β : Fin 4) : ClassN 0 S fun z => D.A 0 z α β := by
  have ha (i : Fin 3) : ClassN 0 S fun z => D.A 0 z i.succ 0 :=
    (D.acceleration_entry i).toN D.length
  induction α using Fin.cases with
  | zero =>
    induction β using Fin.cases with
    | zero => exact ClassN.zero.congr fun z hz => D.boost_zero hz _
    | succ j => exact (ha j).congr fun z hz => (D.boost_symm hz _ j).symm
  | succ h =>
    induction β using Fin.cases with
    | zero => exact ha h
    | succ i => exact D.time_rotation.linear (matrixEntry h i)

/-- The matrix `P = diag(1,X)` of the frame in the basis `(T,∂_{x^i})`. -/
def frameMatrix (z : ChartPoint) : Fin 4 → Fin 4 → ℝ :=
  Fin.cons (Fin.cons 1 fun _ => 0) fun p => Fin.cons 0 fun i => (D.e i.succ z).2 p

theorem frame_expansion {z : ChartPoint} (hz : z ∈ slab S) (α : Fin 4) :
    D.e α z = ∑ a, D.frameMatrix z a α • mixedBasis D.toFramed z a := by
  rw [Fin.sum_univ_succ]
  induction α using Fin.cases with
  | zero => simp [frameMatrix, mixedBasis, D.e_zero hz]
  | succ i =>
    rw [D.e_succ hz i, space_sum]
    simp [frameMatrix, mixedBasis]

theorem frameMatrix_class (a α : Fin 4) : ClassC 0 S fun z => D.frameMatrix z a α := by
  induction a using Fin.cases with
  | zero =>
    induction α using Fin.cases with
    | zero => exact ClassC.const 1
    | succ i => exact ClassC.const 0
  | succ p =>
    induction α using Fin.cases with
    | zero => exact ClassC.const 0
    | succ i => exact (D.frame_entry p i).bounded

/-- The covariant curvature entries are in `ℋ`. -/
theorem curvature_entry (i : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ClassH 0 S (D.R i) := by
  have hR (a b c d : Fin 4) : ClassH 0 S fun z => D.four z (mixedBasis D.toFramed z a)
      (mixedBasis D.toFramed z b) (mixedBasis D.toFramed z c) (mixedBasis D.toFramed z d) :=
    D.curvature_class.linear (EuclideanSpace.proj (a,b,c,d))
  refine (ClassH.sum Finset.univ fun a _ => ClassH.sum Finset.univ fun b _ =>
    ClassH.sum Finset.univ fun c _ => ClassH.sum Finset.univ fun d _ =>
      ClassH.mul ((((D.frameMatrix_class a i.1).mul (D.frameMatrix_class b i.2.1)).mul
        (D.frameMatrix_class c i.2.2.1)).mul (D.frameMatrix_class d i.2.2.2)) (hR a b c d)).congr
          fun z hz => ?_
  rw [Optical.Lapse.Fields.R, D.frame_expansion hz i.1, D.frame_expansion hz i.2.1,
    D.frame_expansion hz i.2.2.1, D.frame_expansion hz i.2.2.2]
  exact four_expand D.toFramed z (mixedBasis D.toFramed z) (D.frameMatrix z) _ _ _ _

/-- **Lemma** `st:fd180-8:connection`. On `[0,S]` the arrays of the spatial connection matrices, of
`a_i = (A₀)^i_0` and of the covariant curvature are in `ℋ`, the matrix `A₀` is in `𝒩` and each
`𝗆 A_μ` is skew. -/
theorem connection_classes :
    ClassH 0 S (arrayField D.spatial) ∧ ClassH 0 S (arrayField D.aa) ∧
    ClassH 0 S (arrayField D.R) ∧ ClassN 0 S (arrayField D.temporal) ∧
    ∀ μ : Fin 4, ∀ z ∈ slab S,
      (Matrix.diagonal sign * D.A μ z)ᵀ = -(Matrix.diagonal sign * D.A μ z) := by
  refine ⟨ClassH.array_iff.mpr fun i => D.connection_entry i.1 i.2.1 i.2.2,
    ClassH.array_iff.mpr D.acceleration_entry, ClassH.array_iff.mpr D.curvature_entry,
    ClassN.array_iff.mpr fun i => D.temporal_entry i.1 i.2, fun μ z hz => ?_⟩
  ext α β
  rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]
  exact D.Aform_skew hz (D.e μ z) β α

end JetData

end Curvature.LowReference
