import Curvature.Aggregation.AngularSlots.FieldBorel

/-!
# Tensor products of slot arrays and linear maps of caps

For Definition `st:fd144-1:slots`. The tensor product of two arrays keeps the slots of the first in
front and has the product of the two lengths. At a fixed point a linear map of the symbol acts on
the components of the cap. A map which multiplies all lengths by a constant multiplies the length
of the cap by it, also where the angular integral diverges. This applies to tensor products with
an array which does not depend on the angle and to permutations of the slots. The integral of the
lengths depends only on the length of the symbol.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Optical.NormalData (Event)
open TransportCap (SliceFrame power)

/-! ### Tensor products of arrays -/

section Tensor

variable {a b : ℕ}

/-- The tensor product of two arrays, with the slots of the first in front. -/
def tensorProd (x : Slots a) (y : Slots b) : Slots (a + b) :=
  WithLp.toLp 2 fun I => x (fun i => I (Fin.castAdd b i)) * y (fun j => I (Fin.natAdd a j))

theorem tensorProd_norm (x : Slots a) (y : Slots b) : ‖tensorProd x y‖ = ‖x‖ * ‖y‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine congrArg Real.sqrt ?_
  rw [Finset.sum_mul_sum,← Fintype.sum_prod_type',← (Fin.appendEquiv a b).symm.sum_comp]
  refine Finset.sum_congr rfl fun I _ => ?_
  change ‖x (fun i => I (Fin.castAdd b i)) * y (fun j => I (Fin.natAdd a j))‖ ^ 2 = _
  rw [norm_mul,mul_pow]
  rfl

theorem tensorProd_enorm (x : Slots a) (y : Slots b) : ‖tensorProd x y‖ₑ = ‖x‖ₑ * ‖y‖ₑ := by
  rw [← ofReal_norm,tensorProd_norm,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]

variable (a b) in
/-- The tensor product as a continuous bilinear map. -/
def tensorL : Slots a →L[ℂ] Slots b →L[ℂ] Slots (a + b) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ tensorProd
    (fun x x' y => by ext I; exact add_mul _ _ _) (fun c x y => by ext I; exact mul_assoc _ _ _)
    (fun x y y' => by ext I; exact mul_add _ _ _)
    (fun c x y => by ext I; exact mul_left_comm _ _ _))
    1 fun x y => ((tensorProd_norm x y).trans_le (by rw [one_mul]))

theorem tensorL_apply (x : Slots a) (y : Slots b) : tensorL a b x y = tensorProd x y := rfl

theorem tensorProd_continuous :
    Continuous fun z : Slots a × Slots b => tensorProd z.1 z.2 :=
  (tensorL a b).continuous₂

theorem tensorProd_add (x : Slots a) (y y' : Slots b) :
    tensorProd x (y + y') = tensorProd x y + tensorProd x y' := map_add (tensorL a b x) y y'

theorem tensorProd_sub (x : Slots a) (y y' : Slots b) :
    tensorProd x (y - y') = tensorProd x y - tensorProd x y' := map_sub (tensorL a b x) y y'

theorem sub_tensorProd (x x' : Slots a) (y : Slots b) :
    tensorProd (x - x') y = tensorProd x y - tensorProd x' y :=
  map_sub ((tensorL a b).flip y) x x'

theorem tensorProd_smul (c : ℂ) (x : Slots a) (y : Slots b) :
    tensorProd x (c • y) = c • tensorProd x y := map_smul (tensorL a b x) c y

theorem smul_tensorProd (c : ℂ) (x : Slots a) (y : Slots b) :
    tensorProd (c • x) y = c • tensorProd x y := map_smul ((tensorL a b).flip y) c x

/-- The permutation of the slots of an array. -/
def slotPerm (π : Fin a ≃ Fin b) : Slots a ≃ₗᵢ[ℂ] Slots b :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr π (Equiv.refl (Fin 3)))

theorem slotPerm_apply (π : Fin a ≃ Fin b) (x : Slots a) (I : Fin b → Fin 3) :
    slotPerm π x I = x fun i => I (π i) := rfl

end Tensor

/-! ### Linear maps of the components -/

section Components

variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup W']
    [NormedSpace ℂ W']

/-- A linear map applied to the components of a cap of rank `k`. -/
def capMap (k : ℕ) (L : W →L[ℂ] W') :
    (PiLp 2 fun _ : Fin k → Fin 3 => W) →L[ℂ] PiLp 2 fun _ : Fin k → Fin 3 => W' :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin k → Fin 3 => W').symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun I => L.comp (PiLp.proj 2 (fun _ : Fin k → Fin 3 => W) I))

theorem capMap_apply (k : ℕ) (L : W →L[ℂ] W') (z : PiLp 2 fun _ : Fin k → Fin 3 => W)
    (I : Fin k → Fin 3) : capMap k L z I = L (z I) := rfl

theorem capMap_norm (k : ℕ) {L : W →L[ℂ] W'} {c : ℝ} (hL : ∀ x, ‖L x‖ = c * ‖x‖) (hc : 0 ≤ c)
    (z : PiLp 2 fun _ : Fin k → Fin 3 => W) : ‖capMap k L z‖ = c * ‖z‖ := by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  simp only [capMap_apply,hL,mul_pow]
  rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

theorem capMap_power (k : ℕ) (L : W →L[ℂ] W') (w : Space) (H : W) :
    capMap k L (power k w H) = power k w (L H) := by
  ext I
  exact map_smul L _ H

end Components

variable {S Kg : ℝ} {κ : PairConstants} {G : ChartedSlab S Kg}

namespace ScalarPair

variable (P : ScalarPair κ G) (m : Fin 2) (e : SliceFrame G.slab) (i : ℤ) (k : ℕ) {q : Event}

section Signed

variable {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup W']
    [NormedSpace ℂ W'] {Y Y₁ Y₂ : Event → Sphere → W} {X : Event → Sphere → W'}

/-- The angular integral of the cap of `Y` converges absolutely at `q`. -/
def Converges (Y : Event → Sphere → W) (q : Event) : Prop :=
  IntegrableOn (P.integrand m e i k Y q) (P.B m) σ

theorem B_measurable : MeasurableSet (P.B m) := (P.cap m).cap_measurable

variable {P m}

theorem integrand_map (L : W →L[ℂ] W') {θ : Sphere} (h : X q θ = L (Y q θ)) :
    P.integrand m e i k X q θ = capMap k L (P.integrand m e i k Y q θ) := by
  rw [integrand,integrand,ChordCap.density,ChordCap.density,map_smul,capMap_power,h]

/-- A linear map of the symbol acts on the components of the cap. -/
theorem A_map [CompleteSpace W] [CompleteSpace W'] (L : W →L[ℂ] W')
    (h : ∀ θ ∈ P.B m, X q θ = L (Y q θ)) (hc : P.Converges m e i k Y q) :
    P.Converges m e i k X q ∧ P.A m e i k X q = capMap k L (P.A m e i k Y q) := by
  have h₁ : ∀ θ ∈ P.B m, P.integrand m e i k X q θ = capMap k L (P.integrand m e i k Y q θ) :=
    fun θ hθ => integrand_map e i k L (h θ hθ)
  refine ⟨((capMap k L).integrable_comp hc).congr ?_,?_⟩
  · exact (ae_restrict_mem (P.B_measurable m)).mono fun θ hθ => (h₁ θ hθ).symm
  · rw [A_apply,A_apply,← ContinuousLinearMap.integral_comp_comm (capMap k L) hc]
    exact setIntegral_congr_fun (P.B_measurable m) h₁

/-- A linear map which multiplies all lengths by a constant multiplies the length of the cap. -/
theorem A_length [CompleteSpace W] [CompleteSpace W'] {L : W →L[ℂ] W'} {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ x, ‖L x‖ = c * ‖x‖) (h : ∀ θ ∈ P.B m, X q θ = L (Y q θ)) :
    ‖P.A m e i k X q‖ = c * ‖P.A m e i k Y q‖ := by
  have h₁ : ∀ θ ∈ P.B m, P.integrand m e i k X q θ = capMap k L (P.integrand m e i k Y q θ) :=
    fun θ hθ => integrand_map e i k L (h θ hθ)
  have h₂ := capMap_norm k hL hc
  rw [A_apply,setIntegral_congr_fun (P.B_measurable m) h₁]
  rcases hc.eq_or_lt with h₀ | h₀
  · have h₃ (z : PiLp 2 fun _ : Fin k → Fin 3 => W) : capMap k L z = 0 := by
      rw [← norm_eq_zero,h₂,← h₀,zero_mul]
    simp only [h₃,integral_zero,norm_zero]
    rw [← h₀,zero_mul]
  · have h₃ : AntilipschitzWith (Real.toNNReal c⁻¹) (capMap (W := W) k L) :=
      AddMonoidHomClass.antilipschitz_of_bound _ fun z => by
        rw [Real.coe_toNNReal _ (inv_pos.mpr h₀).le,h₂,inv_mul_cancel_left₀ h₀.ne']
    rw [ContinuousLinearMap.integral_comp_comm' (capMap k L) h₃,h₂]
    rfl

/-- Reordering the slots of the symbol by a linear isometry preserves the length of the cap. -/
theorem A_isometry [CompleteSpace W] [CompleteSpace W'] (L : W →ₗᵢ[ℂ] W')
    (h : ∀ θ ∈ P.B m, X q θ = L (Y q θ)) : ‖P.A m e i k X q‖ = ‖P.A m e i k Y q‖ := by
  refine (A_length e i k (L := L.toContinuousLinearMap) zero_le_one (fun x => ?_) h).trans
    (one_mul _)
  rw [one_mul]
  exact L.norm_map x

/-- The cap is additive where both angular integrals converge absolutely. -/
theorem A_add (h : ∀ θ ∈ P.B m, Y q θ = Y₁ q θ + Y₂ q θ) (h₁ : P.Converges m e i k Y₁ q)
    (h₂ : P.Converges m e i k Y₂ q) : P.Converges m e i k Y q ∧
      P.A m e i k Y q = P.A m e i k Y₁ q + P.A m e i k Y₂ q := by
  have h₃ : ∀ θ ∈ P.B m, P.integrand m e i k Y q θ =
      P.integrand m e i k Y₁ q θ + P.integrand m e i k Y₂ q θ := fun θ hθ => by
    rw [integrand,integrand,integrand,ChordCap.density,ChordCap.density,ChordCap.density,h θ hθ,
      TransportCap.power_add,smul_add]
  refine ⟨(Integrable.add h₁ h₂).congr ((ae_restrict_mem (P.B_measurable m)).mono fun θ hθ =>
    (h₃ θ hθ).symm),?_⟩
  rw [A_apply,A_apply,A_apply,← integral_add h₁ h₂]
  exact setIntegral_congr_fun (P.B_measurable m) h₃

end Signed

/-! ### The integral of the lengths -/

section Total

variable {W W₁ W₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup W₁]
    [NormedSpace ℂ W₁] [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] {Y : Event → Sphere → W}
    {Y₁ : Event → Sphere → W₁} {Y₂ : Event → Sphere → W₂}

variable {P m}

/-- The integral of the lengths is monotone in the length of the symbol. -/
theorem total_mono (h : ∀ θ ∈ P.B m, ‖Y q θ‖ₑ ≤ ‖Y₁ q θ‖ₑ) :
    P.total m e i k Y q ≤ P.total m e i k Y₁ q := by
  rw [total,total,ChordCap.total_eq,ChordCap.total_eq]
  exact setLIntegral_mono' (P.B_measurable m) fun θ hθ =>
    mul_le_mul' (mul_le_mul' le_rfl (h θ hθ)) le_rfl

/-- A factor which does not depend on the angle can be moved into the symbol. -/
theorem total_factor {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : ∀ θ ∈ P.B m, ‖Y q θ‖ₑ = c * ‖Y₁ q θ‖ₑ) :
    P.total m e i k Y q = c * P.total m e i k Y₁ q := by
  rw [total,total,ChordCap.total_eq,ChordCap.total_eq]
  refine Eq.trans ?_ (lintegral_const_mul' c _ hc)
  refine setLIntegral_congr_fun (P.B_measurable m) fun θ hθ => ?_
  change _ * _ * ‖Y q θ‖ₑ * _ = c * (_ * _ * ‖Y₁ q θ‖ₑ * _)
  rw [h θ hθ]
  ring

/-- The integral of the lengths is subadditive in the length of the symbol. -/
theorem total_add [MeasurableSpace W₁] [OpensMeasurableSpace W₁] (hY : P.Borel m Y₁)
    (hq : q.1 ∈ Icc 0 S) (h : ∀ θ ∈ P.B m, ‖Y q θ‖ₑ ≤ ‖Y₁ q θ‖ₑ + ‖Y₂ q θ‖ₑ) :
    P.total m e i k Y q ≤ P.total m e i k Y₁ q + P.total m e i k Y₂ q := by
  rw [total,total,total,ChordCap.total_eq,ChordCap.total_eq,ChordCap.total_eq]
  have h₁ : AEMeasurable (((P.cap m).capData.operator e).size (-i) k Y₁ q)
      (σ.restrict (P.B m)) := aemeasurable_restrict_of_measurable_subtype (P.B_measurable m)
    (TransportCap.measurable_section (x := q)
      (TransportCap.Operator.size_borel (o := (P.cap m).capData.operator e) hY) ⟨hq,mem_univ _⟩)
  refine le_trans ?_ (lintegral_add_left' h₁ _).le
  refine setLIntegral_mono' (P.B_measurable m) fun θ hθ => ?_
  refine (mul_le_mul' (mul_le_mul' le_rfl (h θ hθ)) le_rfl).trans_eq ?_
  change _ * _ * (_ + _) * _ = _ * _ * _ * _ + _ * _ * _ * _
  ring

variable [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W]

/-- On the slab the angular integral converges absolutely where the integral of the lengths is
finite. -/
theorem converges_iff (hY : P.Borel m Y) (hq : q.1 ∈ Icc 0 S) :
    P.Converges m e i k Y q ↔ P.total m e i k Y q < ⊤ := by
  rw [total,ChordCap.total_eq]
  exact TransportCap.Operator.integrable_iff (o := (P.cap m).capData.operator e) hY
    ⟨hq,mem_univ _⟩

/-- If a symbol is replaced by one whose angular integral converges absolutely, the length of the
cap changes at most by the integral of the lengths of the difference. -/
theorem A_split {Y₀ R : Event → Sphere → W} (hq : q.1 ∈ Icc 0 S)
    (hc : P.Converges m e i k Y₀ q) (hR : P.Borel m R)
    (h : ∀ θ ∈ P.B m, Y q θ = Y₀ q θ + R q θ) :
    ‖P.A m e i k Y q‖ₑ ≤ ‖P.A m e i k Y₀ q‖ₑ + P.total m e i k R q := by
  by_cases ht : P.total m e i k R q < ⊤
  · rw [(A_add e i k h hc ((converges_iff e i k hR hq).mpr ht)).2]
    exact (enorm_add_le _ _).trans (add_le_add le_rfl (P.A_total m e i k R q))
  · rw [not_lt_top_iff.mp ht,add_top]
    exact le_top

end Total

end ScalarPair

end Curvature.Aggregation.CapInputs
