import Curvature.Recovery.LapseStep.Factors
import Curvature.Recovery.LapseStep.Spatial

/-!
# Families that are bounded in the coordinate spaces

For Proposition `st:classical-lapse:jets`. A family of functions on `ℝ³` with times in `J` is
bounded in `C_b^m` or in `H^m` if its members belong to the space with one common bound of the norms
of `st:fm042-1:buffer-spaces`. These families satisfy the product rules, and the inverse of a family
of metric matrices inherits the bounds by successive differentiation of `∂_i B = -B (∂_i g) B`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Matrix Matrix.Norms.Frobenius BoundedContinuousFunction
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Recovery.LapseStep

open Connection.Buffer (Cb H)
open Coulomb (Mat₃)
open Coulomb.Window (exists_map one_bounded)
open Mixed (derivs unitIndex)
open RicciCoordinates (Metric₂ part)
open Sobolev (HasWeakPartial axis)
open Weighted (JetIndex X degree)

section Definitions

variable {V : Type*} [NormedAddCommGroup V]

/-- The functions `f t` with `t ∈ J` are bounded in `C_b^m`. -/
def UniformBounded [NormedSpace ℝ V] (J : Set ℝ) (m : ℕ) (f : ℝ → X → V) : Prop :=
  ∃ C : ℝ, ∀ t ∈ J, ∃ u : Cb m V, Cb.field u = f t ∧ ‖u‖ ≤ C

/-- The functions `f t` with `t ∈ J` are bounded in `H^m`, `sup_J ‖f(t)‖_{H^m} < ∞`. -/
def UniformSobolev [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : Set ℝ) (m : ℕ)
    (f : ℝ → X → V) : Prop :=
  ∃ C : ℝ, ∀ t ∈ J, ∃ u : H m V, H.value m u =ᵐ[volume] f t ∧ ‖u‖ ≤ C

end Definitions

variable {J : Set ℝ} {m : ℕ}

private theorem map_bound {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Y →L[ℝ] Z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : Y, ‖S u‖ ≤ D * ‖u‖ := ⟨‖S‖, norm_nonneg S, S.le_opNorm⟩

/-! ### Bounds in `C_b^m` -/

section Bounded

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : ℝ → X → V}

namespace UniformBounded

theorem congr (hf : UniformBounded J m f) (he : ∀ t ∈ J, g t = f t) : UniformBounded J m g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun t ht => he t ht ▸ hC t ht⟩

theorem add (hf : UniformBounded J m f) (hg : UniformBounded J m g) :
    UniformBounded J m fun t x => f t x + g t x := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun t ht => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC t ht
  obtain ⟨v, hv, hv'⟩ := hD t ht
  exact ⟨u + v, funext fun x => congrArg₂ (· + ·) (congrFun hu x) (congrFun hv x),
    (norm_add_le _ _).trans (add_le_add hu' hv')⟩

theorem linear (hf : UniformBounded J m f) (T : V →L[ℝ] W) :
    UniformBounded J m fun t x => T (f t x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨S, hS⟩ := exists_map m T
  obtain ⟨D, hD, hD'⟩ := map_bound S
  refine ⟨D * C, fun t ht => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC t ht
  exact ⟨S u, funext fun x => by rw [hS, hu],
    (hD' u).trans (mul_le_mul_of_nonneg_left hu' hD)⟩

theorem apply₂ (T : U →L[ℝ] V →L[ℝ] W) {u : ℝ → X → U} (hu : UniformBounded J m u)
    (hf : UniformBounded J m f) : UniformBounded J m fun t x => T (u t x) (f t x) := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨D, hD⟩ := hf
  refine ⟨Connection.Buffer.productFactor m * (‖T‖ * |C| * |D|), fun t ht => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC t ht
  obtain ⟨v, hv, hv'⟩ := hD t ht
  refine ⟨Cb.multiply m T u v, by rw [Cb.multiply_apply, hu, hv], ?_⟩
  exact (Cb.multiply_bound T u v).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left (hu'.trans (le_abs_self C)) (norm_nonneg T))
      (hv'.trans (le_abs_self D)) (norm_nonneg v) (by positivity))
    (Finset.sum_nonneg fun _ _ => by positivity))

theorem mul {u v : ℝ → X → ℝ} (hu : UniformBounded J m u) (hv : UniformBounded J m v) :
    UniformBounded J m fun t x => u t x * v t x :=
  apply₂ (ContinuousLinearMap.mul ℝ ℝ) hu hv

theorem contDiff (hf : UniformBounded J m f) {t : ℝ} (ht : t ∈ J) : ContDiff ℝ m (f t) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨u, hu, -⟩ := hC t ht
  exact hu ▸ Cb.regular u

theorem values_le (hf : UniformBounded J m f) : ∃ C : ℝ, ∀ t ∈ J, ∀ x, ‖f t x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun t ht x => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC t ht
  exact hu ▸ (Cb.norm_le u x).trans hu'

theorem read_le (u : Cb m V) (α : JetIndex m) : ‖Cb.read α u‖ ≤ ‖u‖ := by
  rw [Cb.norm_eq]
  exact Finset.single_le_sum (f := fun α => ‖Cb.read α u‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ α)

/-- Common bounds of the classical partial derivatives through order `m`. -/
theorem of_derivs (hf : ∀ t ∈ J, ContDiff ℝ ∞ (f t))
    (h : ∀ α, degree α ≤ m → ∃ C : ℝ, ∀ t ∈ J, ∀ x, ‖derivs axis α (f t) x‖ ≤ C) :
    UniformBounded J m f := by
  choose! M hM using h
  refine ⟨∑ α : JetIndex m, |M α.val|, fun t ht => ?_⟩
  obtain ⟨u, hu⟩ := (Cb.exists_iff m (f t)).mpr ⟨(hf t ht).of_le (mod_cast le_top), fun α =>
    ⟨M α.val, hM α.val (Weighted.mem_indices.mp α.property) t ht⟩⟩
  refine ⟨u, hu, ?_⟩
  rw [Cb.norm_eq]
  refine Finset.sum_le_sum fun α _ =>
    (BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr fun x => ?_
  rw [Cb.represents, hu]
  exact (hM α.val (Weighted.mem_indices.mp α.property) t ht x).trans (le_abs_self _)

/-- One more order follows from the values and the order of the partial derivatives. -/
theorem step (hf : ∀ t ∈ J, ContDiff ℝ ∞ (f t)) (h₀ : ∃ C : ℝ, ∀ t ∈ J, ∀ x, ‖f t x‖ ≤ C)
    (h : ∀ i, UniformBounded J m fun t x => fderiv ℝ (f t) x (axis i)) :
    UniformBounded J (m + 1) f := by
  refine of_derivs hf fun α hα => ?_
  induction α using Mixed.index_induction with
  | base =>
    obtain ⟨C, hC⟩ := h₀
    exact ⟨C, fun t ht x => by rw [Mixed.derivs_zero]; exact hC t ht x⟩
  | step α i _ =>
    rw [Weighted.degree_step] at hα
    have hd : degree α ≤ m := Nat.le_of_succ_le_succ hα
    obtain ⟨C, hC⟩ := h i
    refine ⟨C, fun t ht x => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hC t ht
    have h₁ : ContDiff ℝ (m + 1 : ℕ) (f t) := (hf t ht).of_le (mod_cast le_top)
    have h₂ := Connection.Buffer.repeated (β := unitIndex i) (α := α) h₁
      (by rw [Weighted.degree_unit]; omega)
    have h₃ : derivs axis (unitIndex i) (f t) = Cb.field u := by
      rw [hu]
      funext y
      have h₄ := Connection.Buffer.step (α := 0) h₁ (by simp [degree]) i y
      rwa [zero_add, Mixed.derivs_zero] at h₄
    rw [add_comm α, ← h₂, h₃, ← Cb.represents u ⟨α, Weighted.mem_indices.mpr hd⟩]
    exact ((Cb.read _ u).norm_coe_le_norm x).trans ((read_le u _).trans hu')

theorem values (hf : ∀ t ∈ J, ContDiff ℝ ∞ (f t)) (h₀ : ∃ C : ℝ, ∀ t ∈ J, ∀ x, ‖f t x‖ ≤ C) :
    UniformBounded J 0 f :=
  of_derivs hf fun α hα => h₀.imp fun C hC t ht x => by
    rw [Weighted.degree_eq_zero.mp (Nat.eq_zero_of_le_zero hα), Mixed.derivs_zero]
    exact hC t ht x

end UniformBounded

theorem uniform_sum {w : Fin 3 → ℝ → X → V} (h : ∀ c, UniformBounded J m (w c)) :
    UniformBounded J m fun t x => ∑ c, w c t x :=
  (((h 0).add (h 1)).add (h 2)).congr fun _ _ => funext fun _ => Fin.sum_univ_three _

/-- The inverse of a smooth family of invertible matrices is smooth. -/
theorem smooth_inverse {G : X → Mat₃} (hG : ContDiff ℝ ∞ G) (hd : ∀ x, (G x).det ≠ 0) :
    ContDiff ℝ ∞ fun x => (G x)⁻¹ := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hu := (G x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hd x))
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ hu.unit).comp x hG.contDiffAt

/-- The entries of the inverse of a family of metric matrices with bounded derivatives. -/
theorem uniform_inverse {G : ℝ → X → Mat₃}
    (hG : ∀ t ∈ J, Metric₂ (G t) univ ∧ ContDiff ℝ ∞ (G t))
    (h₀ : ∃ C : ℝ, ∀ t ∈ J, ∀ x a b, ‖(G t x)⁻¹ a b‖ ≤ C)
    (hD : ∀ m p a b, UniformBounded J m fun t x => part p (G t) x a b) (m : ℕ) (a b : Fin 3) :
    UniformBounded J m fun t x => (G t x)⁻¹ a b := by
  have hs (a b : Fin 3) : ∀ t ∈ J, ContDiff ℝ ∞ fun x => (G t x)⁻¹ a b := fun t ht =>
    (RicciCoordinates.coord a b).contDiff.comp
      (smooth_inverse (hG t ht).2 fun x => (hG t ht).1.inv x (mem_univ x))
  have h₁ (a b : Fin 3) : ∃ C : ℝ, ∀ t ∈ J, ∀ x, ‖(G t x)⁻¹ a b‖ ≤ C :=
    h₀.imp fun C hC t ht x => hC t ht x a b
  induction m generalizing a b with
  | zero => exact .values (hs a b) (h₁ a b)
  | succ m ih =>
    refine .step (hs a b) (h₁ a b) fun i => ?_
    refine ((uniform_sum fun e => uniform_sum fun c => ((ih a c).mul (hD m i c e)).mul
      (ih e b)).linear (-ContinuousLinearMap.id ℝ ℝ)).congr fun t ht => funext fun x => ?_
    have hg := (hG t ht).1
    refine (RicciCoordinates.part_coord (hg.inverse_diff (mem_univ x)) i a b).trans ?_
    rw [hg.inverse_part (mem_univ x), RicciCoordinates.D_apply]
    rfl

end Bounded

/-! ### Bounds in `H^m` -/

section SobolevClass

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {f g : ℝ → X → V}

namespace UniformSobolev

theorem congr (hf : UniformSobolev J m f) (he : ∀ t ∈ J, g t = f t) : UniformSobolev J m g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun t ht => he t ht ▸ hC t ht⟩

theorem add (hf : UniformSobolev J m f) (hg : UniformSobolev J m g) :
    UniformSobolev J m fun t x => f t x + g t x := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun t ht => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC t ht
  obtain ⟨v, hv, hv'⟩ := hD t ht
  refine ⟨u + v, ?_, (norm_add_le _ _).trans (add_le_add hu' hv')⟩
  rw [map_add]
  filter_upwards [hu, hv, Lp.coeFn_add (H.value m u) (H.value m v)] with x h₁ h₂ h
  rw [h, Pi.add_apply, h₁, h₂]

theorem apply₂ (T : U →L[ℝ] V →L[ℝ] W) {u : ℝ → X → U} (hu : UniformBounded J m u)
    (hf : UniformSobolev J m f) : UniformSobolev J m fun t x => T (u t x) (f t x) := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨D, hD⟩ := hf
  refine ⟨Connection.Buffer.productFactor m * (‖T‖ * |C| * |D|), fun t ht => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC t ht
  obtain ⟨v, hv, hv'⟩ := hD t ht
  refine ⟨H.multiply m T u v, ?_, ?_⟩
  · filter_upwards [H.multiply_ae T u v, hv] with x h₁ h₂
    rw [h₁, h₂, hu]
  exact (H.multiply_bound T u v).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left (hu'.trans (le_abs_self C)) (norm_nonneg T))
      (hv'.trans (le_abs_self D)) (norm_nonneg v) (by positivity))
    (Finset.sum_nonneg fun _ _ => by positivity))

theorem linear (hf : UniformSobolev J m f) (T : V →L[ℝ] W) :
    UniformSobolev J m fun t x => T (f t x) := by
  let B : ℝ →L[ℝ] V →L[ℝ] W := ContinuousLinearMap.smulRightL ℝ ℝ (V →L[ℝ] W)
    (ContinuousLinearMap.id ℝ ℝ) T
  obtain ⟨u, hu⟩ := one_bounded m
  have h : UniformBounded J m fun _ (_ : X) => (1:ℝ) := ⟨‖u‖, fun _ _ => ⟨u, hu, le_rfl⟩⟩
  exact (apply₂ B h hf).congr fun t _ => funext fun x => (one_smul ℝ (T (f t x))).symm

/-- The Sobolev embedding `H^{m+2} → C_b^m`. -/
theorem bounded (hf : UniformSobolev J (m + 2) f) (hc : ∀ t ∈ J, Continuous (f t)) :
    UniformBounded J m f := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD, hD'⟩ := map_bound (H.embedding m : H (m + 2) V →L[ℝ] Cb m V)
  refine ⟨D * C, fun t ht => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC t ht
  exact ⟨H.embedding m u, (Continuous.ae_eq_iff_eq volume (Cb.regular _).continuous (hc t ht)).mp
    ((H.embedding_ae u).trans hu), (hD' u).trans (mul_le_mul_of_nonneg_left hu' hD)⟩

/-- The classical partial derivatives lose one order. -/
theorem deriv (hf : UniformSobolev J (m + 1) f) (hs : ∀ t ∈ J, ContDiff ℝ ∞ (f t))
    (i : Fin 3) : UniformSobolev J m fun t x => fderiv ℝ (f t) x (axis i) := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨C, hC⟩ := hf
  have hd : degree (unitIndex i) + m ≤ m + 1 := by rw [Weighted.degree_unit]; omega
  obtain ⟨D, hD, hD'⟩ := map_bound (H.derivative hd : H (m + 1) V →L[ℝ] H m V)
  refine ⟨D * C, fun t ht => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC t ht
  refine ⟨H.derivative hd u, ?_, (hD' u).trans (mul_le_mul_of_nonneg_left hu' hD)⟩
  have h₁ := H.derivative_weak hd u
  have h₂ : HasWeakPartial ⊤ (unitIndex i) (f t) fun x => fderiv ℝ (f t) x (axis i) := by
    rw [HasWeakPartial, Weighted.coordinateDirections_unit]
    exact Sobolev.directional_weak (vs := [axis i])
      (((hs t ht).of_le (m := ((1:ℕ) : ℕ∞ω)) (by simp)).contDiffOn) (by simp)
  have h₃ := (h₁.congr (by simpa using hu) .rfl).unique h₂
  rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h₃

/-- The members are square integrable with one bound of the norms. -/
theorem lebesgue (hf : UniformSobolev J m f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ J, MemLp (f t) 2 volume ∧ lpNorm (f t) 2 volume ≤ C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|C|, abs_nonneg C, fun t ht => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hC t ht
  have h := (memLp_congr_ae hu).mp (Lp.memLp (H.value m u))
  refine ⟨h, ?_⟩
  rw [← toReal_eLpNorm h.aestronglyMeasurable, ← eLpNorm_congr_ae hu, ← Lp.norm_def]
  refine le_trans ?_ (hu'.trans (le_abs_self C))
  rw [H.norm_eq]
  exact Finset.single_le_sum (f := fun α => ‖H.read α u‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (Connection.Buffer.zero m))

end UniformSobolev

end SobolevClass

/-- The product rules hold for uniformly bounded families with smooth members. -/
theorem uniform_factors (J : Set ℝ) : Factors J (fun u => ∀ m, UniformBounded J m u)
    (fun u => (∀ t ∈ J, ContDiff ℝ ∞ (u t)) ∧ ∀ m, UniformSobolev J m u) where
  congr hu he := ⟨fun t ht => he t ht ▸ hu.1 t ht, fun m => (hu.2 m).congr he⟩
  add hu hv := ⟨fun t ht => (hu.1 t ht).add (hv.1 t ht), fun m => (hu.2 m).add (hv.2 m)⟩
  scale c _ hu := ⟨fun t ht => contDiff_const.mul (hu.1 t ht), fun m =>
    (hu.2 m).linear (c • ContinuousLinearMap.id ℝ ℝ)⟩
  mul hu hv := ⟨fun t ht => (contDiff_infty.mpr fun m => (hu m).contDiff ht).mul (hv.1 t ht),
    fun m => UniformSobolev.apply₂ (ContinuousLinearMap.mul ℝ ℝ) (hu m) (hv.2 m)⟩
  bounded hu m := (hu.2 (m + 2)).bounded fun t ht => (hu.1 t ht).continuous
  deriv i _ hu := ⟨fun t ht => Elliptic.DifferenceQuotient.coord_smooth (hu.1 t ht) i,
    fun m => (hu.2 (m + 1)).deriv hu.1 i⟩

end Curvature.Recovery.LapseStep
