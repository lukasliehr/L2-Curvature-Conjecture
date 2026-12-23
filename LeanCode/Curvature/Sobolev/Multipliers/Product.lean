import Curvature.Sobolev.Multipliers.Bounded
import Curvature.Connection.Buffer.Bounds
import Curvature.Elliptic.SpatialLeibniz

/-!
# Bounded multipliers for integer Sobolev spaces

Lemma 7.27 (`st:fm007-2:multipliers`). For a compactly supported smooth second factor the
Leibniz formula is Lemma 7.18 with the smooth and the weak factor interchanged. The formula
is continuous in the second factor, the range of the derivative lists is closed and the tests are
dense, so it holds on all of `H^m`. The binomial coefficients at one index sum to `2^|γ|`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology SchwartzMap
noncomputable section

namespace Curvature.Sobolev.Multipliers

open Weighted (X Index JetIndex degree)
open Mixed (derivs subindices binomial)
open Connection.Buffer (H Tuple zero bundle join productFactor right_degree)
open Elliptic.GradientEstimates (total_binomial)

variable {m : ℕ} {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The coefficient is symmetric under the reflection of the lower interval. -/
theorem binomial_reflect {α β : Index} (h : β ≤ α) : binomial α (α - β) = binomial α β :=
  Finset.prod_congr rfl fun i _ => Nat.choose_symm (h i)

/-- Reflection of the lower interval of an index. -/
theorem sum_reflect {A : Type*} [AddCommMonoid A] (α : Index) (f : Index → Index → A) :
    ∑ β ∈ subindices α, binomial α β • f (α - β) β =
      ∑ β ∈ subindices α, binomial α β • f β (α - β) := by
  have hm : ∀ β ∈ subindices α, α - β ∈ subindices α := fun β _ =>
    Mixed.mem_subindices.mpr fun i => Nat.sub_le _ _
  have hr : ∀ β ∈ subindices α, α - (α - β) = β := fun β hβ =>
    funext fun i => Nat.sub_sub_self (Mixed.mem_subindices.mp hβ i)
  refine Finset.sum_nbij' (fun β => α - β) (fun β => α - β) hm hm hr hr fun β hβ => ?_
  rw [binomial_reflect (Mixed.mem_subindices.mp hβ), hr β hβ]

/-- The pointwise product of an essentially bounded and a square integrable class. -/
def productInf (B : E →L[ℝ] F →L[ℝ] G) : LInf E →L[ℝ] L2Class 3 F →L[ℝ] L2Class 3 G :=
  B.holderL volume ⊤ 2 2

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem productInf_ae (B : E →L[ℝ] F →L[ℝ] G) (f : LInf E) (g : L2Class 3 F) :
    (productInf B f g : X → G) =ᵐ[volume] fun x => B (f x) (g x) := B.coeFn_holder (r := 2) f g

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem productInf_bound (B : E →L[ℝ] F →L[ℝ] G) (f : LInf E) (g : L2Class 3 F) :
    ‖productInf B f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := B.norm_holder_apply_apply_le (r := 2) f g

/-- The weak derivative of any index of a bounded field, zero beyond the order. -/
def derivW (α : Index) : W m E →L[ℝ] LInf E :=
  if hα : degree α ≤ m then W.read ⟨α, Weighted.mem_indices.mpr hα⟩ else 0

/-- The weak derivative of any index of a Sobolev field, zero beyond the order. -/
def derivH (α : Index) : H m F →L[ℝ] L2Class 3 F :=
  if hα : degree α ≤ m then H.read ⟨α, Weighted.mem_indices.mpr hα⟩ else 0

theorem derivW_eq {α : Index} (hα : degree α ≤ m) :
    derivW (m := m) (E := E) α = W.read ⟨α, Weighted.mem_indices.mpr hα⟩ := dif_pos hα

theorem derivH_eq {α : Index} (hα : degree α ≤ m) :
    derivH (m := m) (F := F) α = H.read ⟨α, Weighted.mem_indices.mpr hα⟩ := dif_pos hα

theorem derivW_norm_le (α : Index) (h : W m E) : ‖derivW α h‖ ≤ ‖h‖ := by
  by_cases hα : degree α ≤ m
  · rw [derivW_eq hα]
    exact W.read_norm_le _ h
  · rw [derivW, dif_neg hα, zero_apply, norm_zero]
    exact norm_nonneg h

theorem derivH_norm_le (α : Index) (v : H m F) : ‖derivH α v‖ ≤ ‖v‖ := by
  by_cases hα : degree α ≤ m
  · rw [derivH_eq hα]
    exact PiLp.norm_apply_le v.val _
  · rw [derivH, dif_neg hα, zero_apply, norm_zero]
    exact norm_nonneg v

theorem derivW_zero (h : W m E) : derivW 0 h = W.value m h := by
  rw [derivW_eq (by simp)]
  rfl

theorem derivH_zero (v : H m F) : derivH 0 v = H.value m v := by
  rw [derivH_eq (by simp)]
  rfl

theorem derivW_weak (h : W m E) {α : Index} (hα : degree α ≤ m) :
    HasWeakPartial ⊤ α (W.value m h) (derivW α h) := by
  rw [derivW_eq hα]
  exact W.weak_partial h ⟨α, Weighted.mem_indices.mpr hα⟩

theorem derivH_weak (v : H m F) {α : Index} (hα : degree α ≤ m) :
    HasWeakPartial ⊤ α (H.value m v) (derivH α v) := by
  rw [derivH_eq hα]
  exact H.weak_partial v ⟨α, Weighted.mem_indices.mpr hα⟩

theorem derivH_schwartz (φ : 𝓢(X, F)) {α : Index} (hα : degree α ≤ m) :
    ⇑(derivH α (H.ofSchwartz m φ)) =ᵐ[volume] derivs axis α φ := by
  rw [derivH_eq hα]
  exact H.read_schwartz φ _

/-- The Leibniz sum at one index. -/
def leibniz (B : E →L[ℝ] F →L[ℝ] G) (γ : Index) : W m E →L[ℝ] H m F →L[ℝ] L2Class 3 G :=
  ∑ η ∈ subindices γ, (binomial γ η : ℝ) • (productInf B).bilinearComp (derivW η) (derivH (γ - η))

omit [FiniteDimensional ℝ G] in
theorem leibniz_apply (B : E →L[ℝ] F →L[ℝ] G) (γ : Index) (h : W m E) (v : H m F) :
    leibniz B γ h v = ∑ η ∈ subindices γ,
      (binomial γ η : ℝ) • productInf B (derivW η h) (derivH (γ - η) v) := by
  simp only [leibniz, sum_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply]

omit [FiniteDimensional ℝ G] [InnerProductSpace ℝ G] in
private theorem ae_sum {S : Finset Index} (f : Index → L2Class 3 G) (g : Index → X → G)
    (h : ∀ i ∈ S, ⇑(f i) =ᵐ[volume] g i) :
    ⇑(∑ i ∈ S, f i : L2Class 3 G) =ᵐ[volume] fun x => ∑ i ∈ S, g i x := by
  refine (Lp.coeFn_finsetSum S f).trans ?_
  filter_upwards [(eventually_all_finset S).mpr h] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hx

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem term_ae (B : E →L[ℝ] F →L[ℝ] G) (n : ℕ) (f : LInf E) (g : L2Class 3 F) :
    ⇑((n : ℝ) • productInf B f g) =ᵐ[volume] fun x => n • B (f x) (g x) := by
  filter_upwards [Lp.coeFn_smul (n : ℝ) (productInf B f g), productInf_ae B f g] with x hx hy
  rw [hx, Pi.smul_apply, hy, Nat.cast_smul_eq_nsmul]

omit [FiniteDimensional ℝ G] in
theorem leibniz_ae (B : E →L[ℝ] F →L[ℝ] G) (γ : Index) (h : W m E) (v : H m F) :
    ⇑(leibniz B γ h v) =ᵐ[volume] fun x => ∑ η ∈ subindices γ,
      binomial γ η • B (derivW η h x) (derivH (γ - η) v x) := by
  rw [leibniz_apply]
  exact ae_sum _ (fun η x => binomial γ η • B (derivW η h x) (derivH (γ - η) v x))
    fun η _ => term_ae B _ _ _

theorem zero_sub_zero : (0 : Index) - 0 = 0 := funext fun _ => rfl

private theorem sum_at_zero {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : Index → A) :
    ∑ η ∈ subindices (0 : Index), (binomial (0 : Index) η : ℝ) • f η = f 0 := by
  rw [Mixed.subindices_zero, Finset.sum_singleton, Mixed.binomial_zero, Nat.cast_one, one_smul]

private theorem sum_bound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (γ : Index)
    (f : Index → A) {K : ℝ} (hf : ∀ η, ‖f η‖ ≤ K) :
    ‖∑ η ∈ subindices γ, (binomial γ η : ℝ) • f η‖ ≤ (2:ℝ) ^ degree γ * K := by
  rw [← total_binomial, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hf η) (Nat.cast_nonneg _)

omit [FiniteDimensional ℝ G] in
theorem leibniz_zero (B : E →L[ℝ] F →L[ℝ] G) (h : W m E) (v : H m F) :
    leibniz B 0 h v = productInf B (W.value m h) (H.value m v) := by
  rw [leibniz_apply]
  refine (sum_at_zero fun η => productInf B (derivW η h) (derivH (0 - η) v)).trans ?_
  have e : derivH (0 - 0) v = H.value m v := by rw [zero_sub_zero]; exact derivH_zero v
  exact congrArg₂ (fun a b => productInf B a b) (derivW_zero h) e

omit [FiniteDimensional ℝ G] in
theorem leibniz_bound (B : E →L[ℝ] F →L[ℝ] G) {C : ℝ} (hC : ‖B‖ ≤ C) (γ : Index) (h : W m E)
    (v : H m F) : ‖leibniz B γ h v‖ ≤ (2:ℝ) ^ degree γ * (C * ‖h‖ * ‖v‖) := by
  have hC₀ : 0 ≤ C := (norm_nonneg B).trans hC
  rw [leibniz_apply]
  refine sum_bound γ (fun η => productInf B (derivW η h) (derivH (γ - η) v)) fun η => ?_
  have h₁ := derivW_norm_le η h
  have h₂ := derivH_norm_le (γ - η) v
  refine (productInf_bound B (derivW η h) (derivH (γ - η) v)).trans ?_
  gcongr

variable [FiniteDimensional ℝ E]

private theorem core_partial (B : E →L[ℝ] F →L[ℝ] G) (h : W m E) (φ : 𝓢(X, F)) {γ : Index}
    (hγ : degree γ ≤ m) :
    HasWeakPartial ⊤ γ (leibniz B 0 h (H.ofSchwartz m φ)) (leibniz B γ h (H.ofSchwartz m φ)) := by
  have hl := Elliptic.spatial_leibniz B.flip (a := ⇑φ) (w := ⇑(W.value m h))
    (D := fun α => ⇑(derivW α h)) (j := m) φ.smooth' (fun α hα => derivW_weak h hα) hγ
  refine hl.congr (ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
  · have h₀ := derivH_schwartz (m := m) φ (α := 0) (by simp)
    rw [derivH_zero, Mixed.derivs_zero] at h₀
    rw [leibniz_zero]
    filter_upwards [productInf_ae B (W.value m h) (H.value m (H.ofSchwartz m φ)), h₀] with x hx hy
    rw [hx, hy]
    rfl
  · have hs : ∀ η ∈ subindices γ, ∀ᵐ x ∂(volume : Measure X),
        derivH (γ - η) (H.ofSchwartz m φ) x = derivs axis (γ - η) φ x :=
      fun η _ => derivH_schwartz φ ((right_degree _ _).trans hγ)
    filter_upwards [leibniz_ae B γ h (H.ofSchwartz m φ), (eventually_all_finset _).mpr hs]
      with x hx hy
    rw [hx]
    refine (sum_reflect γ fun α β => B (derivW α h x) (derivs axis β φ x)).trans ?_
    exact Finset.sum_congr rfl fun η hη => by rw [hy η hη]

/-- The list of Leibniz sums is a derivative list. -/
theorem leibniz_mem (B : E →L[ℝ] F →L[ℝ] G) (h : W m E) (v : H m F) :
    WithLp.toLp 1 (fun γ : JetIndex m => leibniz B γ.val h v) ∈ H m G := by
  let L : H m F →L[ℝ] Tuple m (L2Class 3 G) := join fun γ => leibniz B γ.val h
  have hc : IsClosed (L ⁻¹' (H m G : Set (Tuple m (L2Class 3 G)))) :=
    (H.closed _ _).preimage L.continuous
  refine closure_minimal ?_ hc (H.dense m v)
  rintro _ ⟨φ, _, rfl⟩
  exact (H.mem_iff _).mpr fun γ => core_partial B h φ (Weighted.mem_indices.mp γ.property)

/-- Multiplication of `H^m` by `W^{m,∞}` through a bilinear map of the values. -/
def multiply (m : ℕ) (B : E →L[ℝ] F →L[ℝ] G) : W m E →L[ℝ] H m F →L[ℝ] H m G :=
  bundle (fun γ : JetIndex m => leibniz B γ.val) (H m G) (leibniz_mem B)

theorem read_multiply (B : E →L[ℝ] F →L[ℝ] G) (h : W m E) (v : H m F) (γ : JetIndex m) :
    H.read γ (multiply m B h v) = leibniz B γ.val h v := rfl

theorem value_multiply (B : E →L[ℝ] F →L[ℝ] G) (h : W m E) (v : H m F) :
    H.value m (multiply m B h v) = productInf B (W.value m h) (H.value m v) :=
  leibniz_zero B h v

theorem multiply_ae (B : E →L[ℝ] F →L[ℝ] G) (h : W m E) (v : H m F) :
    ⇑(H.value m (multiply m B h v)) =ᵐ[volume] fun x => B (W.value m h x) (H.value m v x) := by
  rw [value_multiply]
  exact productInf_ae B _ _

/-- The product bound with a bound of the bilinear map on the values. -/
theorem multiply_bound (B : E →L[ℝ] F →L[ℝ] G) {C : ℝ} (hC : ‖B‖ ≤ C) (h : W m E) (v : H m F) :
    ‖multiply m B h v‖ ≤ C * productFactor m * ‖h‖ * ‖v‖ := by
  rw [H.norm_eq]
  refine (Finset.sum_le_sum fun γ _ => leibniz_bound B hC γ.val h v).trans_eq ?_
  rw [← Finset.sum_mul, productFactor]
  ring

/-- **Bounded multipliers.** For a bilinear map with `|β(a,b)| ≤ C |a| |b|` the product of a class
in `W^{m,∞}` and one in `H^m` is in `H^m`, with the Leibniz formula and the constant
`C ∑_{|γ| ≤ m} 2^{|γ|}`. -/
theorem multiplier (β : E →ₗ[ℝ] F →ₗ[ℝ] G) {C : ℝ} (hC : 0 ≤ C)
    (hβ : ∀ a b, ‖β a b‖ ≤ C * ‖a‖ * ‖b‖) (h : W m E) (v : H m F) :
    ∃ w : H m G, ⇑(H.value m w) =ᵐ[volume] (fun x => β (W.value m h x) (H.value m v x)) ∧
      (∀ γ : JetIndex m, HasWeakPartial ⊤ γ.val (fun x => β (W.value m h x) (H.value m v x))
          (H.read γ w) ∧
        ⇑(H.read γ w) =ᵐ[volume] fun x => ∑ η ∈ subindices γ.val,
          binomial γ.val η • β (derivW η h x) (derivH (γ.val - η) v x)) ∧
      ‖w‖ ≤ C * (∑ γ : JetIndex m, (2:ℝ) ^ degree γ.val) * ‖h‖ * ‖v‖ := by
  let B : E →L[ℝ] F →L[ℝ] G := β.mkContinuous₂ C hβ
  have hv := multiply_ae B h v
  refine ⟨multiply m B h v, hv, fun γ => ⟨?_, leibniz_ae B γ.val h v⟩,
    multiply_bound B (LinearMap.mkContinuous₂_norm_le _ hC _) h v⟩
  exact (H.weak_partial (multiply m B h v) γ).congr (ae_restrict_of_ae hv)
    (ae_restrict_of_ae (EventuallyEq.refl _ _))

end Curvature.Sobolev.Multipliers
