import Curvature.Coulomb.Window.LeafClasses
import Curvature.Graph.WeakCoordinates.Multi

/-!
# The coordinate class of functions with square integrable first and second derivatives

For Lemma `st:fd043-1:window-spaces`. The coordinate space `X(V)` consists of the classes in
`L⁶` whose first and second derivatives are square integrable. On a coordinate leaf it is the
space `X_g(V)`, and also the space `Y_g(V)`, with an equivalent norm.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field WeakGradient WeakHessian classicalHessian)
open Window (EquivalentNorm)
open Sobolev (axis HasWeakDeriv classicalGradient)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Slots of rank zero. -/
def slotsZero (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V →ₗᵢ[ℝ] Slots 0 V where
  toFun v := WithLp.toLp 2 fun _ => v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖(WithLp.toLp 2 fun _ : Fin 0 → Fin 3 => v : Slots 0 V)‖ = _
    rw [PiLp.norm_eq_of_L2, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg v)]

theorem slotArray_function (v : X → V) : slotArray (function v) = slotsZero V ∘ v := rfl

theorem fieldOne_axis (F : X → Form V) (x : X) (K : Fin 1 → Fin 3) :
    fieldOne F x (tupleAxis K) = F x (K 0) := ofEntries_axis _ x K

theorem differential_fieldOne (φ : X → V) : differential φ = fieldOne (classicalGradient φ) :=
  funext fun x => field_ext fun K => ((entry_refl (differential φ) K x).symm.trans
    (entry_differential K x)).trans (fieldOne_axis (classicalGradient φ) x K).symm

variable [FiniteDimensional ℝ V]

/-- The differential from the class `X(V)` to the one-forms of class `H¹`. -/
def dX (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Elliptic.X ℝ V →ₗᵢ[ℝ] H1 ℝ (Form V) where
  toFun v := ⟨WithLp.toLp 1 (v.gradient, v.hessian), v.weak_second⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖(⟨WithLp.toLp 1 (v.gradient, v.hessian), v.weak_second⟩ : H1 ℝ (Form V))‖ = _
    rw [H1.norm_eq, Elliptic.X.norm_eq]
    rfl

theorem dX_value (v : Elliptic.X ℝ V) : (dX V v).value = v.gradient := rfl
theorem dX_gradient (v : Elliptic.X ℝ V) : (dX V v).gradient = v.hessian := rfl

/-- A test function on `ℝ³` as a test function of the manifold. -/
def toTests (φ : Sobolev.Homogeneous.Test V) : Tests X V :=
  ⟨φ, φ.contDiff.contMDiff, φ.hasCompactSupport⟩

omit [FiniteDimensional ℝ V] in
theorem toTests_val (φ : Sobolev.Homogeneous.Test V) : (toTests φ).val = ⇑φ := rfl

namespace CoordinateLeaf

variable (S : CoordinateLeaf)

omit [FiniteDimensional ℝ V] in
theorem cov_differential {φ : X → V} (hφ : ContDiff ℝ ∞ φ) :
    cov S.riem.toSmoothMetric (differential φ) =
      fieldTwo fun x => classicalHessian φ x - S.connection V x (classicalGradient φ x) := by
  rw [differential_fieldOne, S.cov_fieldOne (Elliptic.classicalGradient_smooth hφ)]
  rfl

theorem covL_fields (F : H1 ℝ (Form V)) {f : X → Form V} {D : X → Form (Form V)}
    (h₁ : ⇑F.value =ᵐ[volume] f) (h₂ : ⇑F.gradient =ᵐ[volume] D) :
    ∀ᵐ x, fieldTwo (fun x => D x - S.connection V x (f x)) x = fieldTwo (S.covL V F) x := by
  refine fieldTwo_congr ?_
  filter_upwards [S.covL_ae F, h₁, h₂] with x h h₁ h₂
  rw [h, h₁, h₂]

theorem test_fields (φ : Sobolev.Homogeneous.Test V) :
    (∀ᵐ x, differential φ x = fieldOne (Elliptic.X.ofTest ℝ φ).gradient x) ∧
    ∀ᵐ x, cov S.riem.toSmoothMetric (differential φ) x =
      fieldTwo (S.covL V (dX V (Elliptic.X.ofTest ℝ φ))) x := by
  constructor
  · rw [differential_fieldOne]
    exact fieldOne_congr (Elliptic.X.ofTest_gradient ℝ φ).symm
  · rw [S.cov_differential φ.contDiff]
    exact S.covL_fields (dX V (Elliptic.X.ofTest ℝ φ)) (Elliptic.X.ofTest_gradient ℝ φ)
      (Elliptic.X.ofTest_hessian ℝ φ)

/-- Convergence of coordinate classes is convergence in the lengths of the leaf. -/
theorem length_tendsto {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {i : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ι : A →ₗᵢ[ℝ] Slots i V) {T : Lp A p (volume : Measure X)}
    {T' : ℕ → Lp A p (volume : Measure X)} (h : Tendsto T' atTop (𝓝 T)) {U : Field X V i}
    {W : ℕ → Field X V i} (hU : ∀ᵐ x, slotArray U x = ι (T x))
    (hW : ∀ n, ∀ᵐ x, slotArray (W n) x = ι (T' n x)) :
    Tendsto (fun n => eLpNorm (length S.riem (U - W n)) p (volumeMeasure S.riem)) atTop
      (𝓝 0) := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' T' T).mp h
  have hs := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (√S.ratio ^ i * S.ratio ^ (3/2:ℝ))) ht
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
    fun n => ?_
  refine (norm_comparison S.riem S.one_le S.comparable Fact.out _).1.trans (le_of_eq ?_)
  refine congrArg (ENNReal.ofReal (√S.ratio ^ i * S.ratio ^ (3/2:ℝ)) * ·)
    (eLpNorm_congr_norm_ae ?_)
  filter_upwards [hU, hW n] with x h₁ h₂
  change ‖slotArray U x - slotArray (W n) x‖ = _
  rw [h₁, h₂, ← map_sub, ι.norm_map, norm_sub_rev, Pi.sub_apply]

section Regularity

variable {i : ℕ} {U : Field X V i} {p : ℝ≥0∞} {χ : OpenPartialHomeomorph X X}

omit [FiniteDimensional ℝ V] in
/-- The Cartesian array of a field in a chart, as a constant local limit. -/
theorem array_local (hp : 2 ≤ p) (hU : MemLp (slotArray U) p (volumeMeasure S.riem))
    (hχ : χ ∈ maximalAtlas I ∞ X) : LocalLimit ⟨χ.target, χ.open_target⟩
      (fun _ : ℕ => slotArray U ∘ χ.symm) (slotArray U ∘ χ.symm) := by
  have hl := Hilbert.ManifoldEnergy.chart_localL2 S.riem hχ hp (fun _ : ℕ => hU) hU (by
    simp only [sub_self, eLpNorm_zero]
    exact tendsto_const_nhds)
  exact ⟨hl, fun _ K hK hk => (hl K hK hk).1.1⟩

omit [FiniteDimensional ℝ V] in
theorem entry_local (hp : 2 ≤ p) (hU : MemLp (slotArray U) p (volumeMeasure S.riem))
    (hχ : χ ∈ maximalAtlas I ∞ X) (J : Fin i → Fin 3) {K : Set X} (hK : K ⊆ χ.target)
    (hk : IsCompact K) : MemLp (entry χ U J) 2 (volume.restrict K) := by
  have h := (((S.array_local hp hU hχ).clm (entryMap_continuous hχ J)).tendsto K hK hk).1
  simpa only [Function.comp_apply, entryMap_apply] using h

omit [FiniteDimensional ℝ V] in
theorem slots_local (hp : 2 ≤ p) (hU : MemLp (slotArray U) p (volumeMeasure S.riem))
    (hχ : χ ∈ maximalAtlas I ∞ X) (a : Fin 3) (J : Fin i → Fin 3) {K : Set X}
    (hK : K ⊆ χ.target) (hk : IsCompact K) :
    MemLp (slots S.g χ U a J) 2 (volume.restrict K) := by
  have h := (((S.array_local hp hU hχ).clm (slotsMap_continuous S.riem hχ a J)).tendsto K hK hk).1
  simpa only [Function.comp_apply, slotsMap_apply] using h

omit [FiniteDimensional ℝ V] in
/-- Two weak covariant derivatives with locally square integrable arrays give local `H²`
regularity in every chart. -/
theorem localSobolev_two [CompleteSpace V] {v : X → V} {w : Field X V 1} {h : Field X V 2}
    (hp : 2 ≤ p) (hv : MemLp (slotArray (function v)) p (volumeMeasure S.riem))
    (hw : MemLp (slotArray w) 2 (volumeMeasure S.riem))
    (hh : MemLp (slotArray h) 2 (volumeMeasure S.riem))
    (h₁ : WeakCov S.g (function v) w) (h₂ : WeakCov S.g w h) :
    LocalSobolev 2 (function v) := by
  intro χ hχ J
  have hd := weakCov_function.mp h₁ χ hχ
  refine Graph.localW2_two.mp fun α hα => ?_
  rcases Graph.order_two_cases (Weighted.mem_indices.mp hα) with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · refine ⟨_, fun K hK hk => S.entry_local hp hv hχ J hK hk, ?_⟩
    rw [Sobolev.HasWeakPartial, Sobolev.coordinateDirections_zero]
    exact HasWeakDeriv.refl (hd 0).source
  · refine ⟨_, fun K hK hk => S.entry_local le_rfl hw hχ (fun _ => a) hK hk, ?_⟩
    rw [Sobolev.HasWeakPartial, Weighted.coordinateDirections_unit]
    exact hd a
  · refine ⟨_, fun K hK hk => (S.entry_local le_rfl hh hχ (Fin.cons b fun _ => a) hK hk).add
      (S.slots_local le_rfl hw hχ b (fun _ => a) hK hk), ?_⟩
    exact ((hd a).append (h₂ χ hχ b fun _ => a)).perm (Graph.second_directions a b).symm

end Regularity

/-- The norm of `X_g(V)` on the coordinate class. -/
def normX (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    EquivalentNorm (Elliptic.X ℝ V) := (S.normH V).comap (dX V)

theorem normX_size (v : Elliptic.X ℝ V) : (S.normX V).size v =
    size S.riem 2 (fieldOne v.gradient) + size S.riem 2 (fieldTwo (S.covL V (dX V v))) := rfl

theorem normX_dX (v : Elliptic.X ℝ V) : (S.normH V).size (dX V v) = (S.normX V).size v := rfl

local instance six_fact : Fact ((1:ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

/-- Test functions converging in the coordinate class, with their derivatives. -/
theorem test_limits (v : Elliptic.X ℝ V) : ∃ φ : ℕ → Sobolev.Homogeneous.Test V,
    Tendsto (fun n => (Elliptic.X.ofTest ℝ (φ n)).value) atTop (𝓝 v.value) ∧
    Tendsto (fun n => (Elliptic.X.ofTest ℝ (φ n)).gradient) atTop (𝓝 v.gradient) ∧
    Tendsto (fun n => S.covL V (dX V (Elliptic.X.ofTest ℝ (φ n)))) atTop
      (𝓝 (S.covL V (dX V v))) := by
  obtain ⟨φ, hφ⟩ := v.approximate
  exact ⟨φ, ((Elliptic.X.valueL ℝ V).continuous.tendsto v).comp hφ,
    ((Elliptic.X.gradientL ℝ V).continuous.tendsto v).comp hφ,
    (((S.covL V).continuous.comp (dX V).continuous).tendsto v).comp hφ⟩

theorem test_arrays (φ : Sobolev.Homogeneous.Test V) :
    (∀ᵐ x, slotArray (function ⇑φ) x = slotsZero V ((Elliptic.X.ofTest ℝ φ).value x)) ∧
    (∀ᵐ x, slotArray (differential φ) x = slotsOne V ((Elliptic.X.ofTest ℝ φ).gradient x)) ∧
    ∀ᵐ x, slotArray (cov S.riem.toSmoothMetric (differential φ)) x =
      slotsTwo V (S.covL V (dX V (Elliptic.X.ofTest ℝ φ)) x) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [Elliptic.X.ofTest_ae ℝ φ] with x hx
    exact congrArg (slotsZero V) hx.symm
  · filter_upwards [(S.test_fields φ).1] with x hx
    refine Eq.trans (PiLp.ext fun K => ?_) (congrFun (slotArray_one _) x)
    exact congrArg (fun T => T (tupleAxis K)) hx
  · filter_upwards [(S.test_fields φ).2] with x hx
    refine Eq.trans (PiLp.ext fun K => ?_) (congrFun (slotArray_two _) x)
    exact congrArg (fun T => T (tupleAxis K)) hx

theorem weak_differential (v : Elliptic.X ℝ V) :
    WeakCov S.g (function ⇑v.value) (fieldOne v.gradient) := by
  obtain ⟨φ, l₁, l₂, -⟩ := S.test_limits v
  have hw (n : ℕ) : WeakCov S.g (function (Elliptic.X.ofTest ℝ (φ n)).value)
      (fieldOne (Elliptic.X.ofTest ℝ (φ n)).gradient) := by
    have hs := smooth_function.mpr (φ n).contDiff.contMDiff
    have h := hs.weak S.riem.toSmoothMetric
    rw [differential_eq S.riem.toSmoothMetric (φ n).contDiff.contMDiff] at h
    refine h.congr S.riem ((ae_density S.riem).mpr ?_) ((ae_density S.riem).mpr
      (S.test_fields (φ n)).1)
    filter_upwards [Elliptic.X.ofTest_ae ℝ (φ n)] with x hx
    exact congrArg (fun y : V => function (fun _ : X => y) x) hx.symm
  have h₁ := S.tendsto_slots (slotsZero V) l₁
  have h₂ := S.tendsto_slots (slotsOne V) l₂
  have hm₁ (n : ℕ) := (S.tendsto_slots (slotsZero V)
    (tendsto_const_nhds (x := (Elliptic.X.ofTest ℝ (φ n)).value))).1
  have hm₂ (n : ℕ) := (S.tendsto_slots (slotsOne V)
    (tendsto_const_nhds (x := (Elliptic.X.ofTest ℝ (φ n)).gradient))).1
  refine WeakCov.closed S.riem (by norm_num : (2:ℝ≥0∞) ≤ 6) le_rfl hw ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [slotArray_function] using hm₁
  · simpa only [slotArray_one] using hm₂
  · simpa only [slotArray_function] using h₁.1
  · simpa only [slotArray_one] using h₂.1
  · simpa only [slotArray_function] using h₁.2
  · simpa only [slotArray_one] using h₂.2

/-- Compactly supported smooth functions approximate a coordinate class in the norms of the
leaf. -/
theorem approximation_leaf (v : Elliptic.X ℝ V) : ∃ φ : ℕ → Tests X V, Tendsto (fun n =>
    eLpNorm (⇑v.value - (φ n).val) 6 (volumeMeasure S.riem) +
      eLpNorm (length S.riem (fieldOne v.gradient - differential (φ n).val)) 2
        (volumeMeasure S.riem) +
      eLpNorm (length S.riem (fieldTwo (S.covL V (dX V v)) -
        cov S.riem.toSmoothMetric (differential (φ n).val))) 2 (volumeMeasure S.riem)) atTop
          (𝓝 0) := by
  obtain ⟨φ, l₀, l₁, l₂⟩ := S.test_limits v
  have t₀ := S.length_tendsto (slotsZero V) l₀ (U := function ⇑v.value)
    (W := fun n => function (φ n)) (.of_forall fun x => rfl) fun n => (S.test_arrays (φ n)).1
  have t₁ := S.length_tendsto (slotsOne V) l₁ (U := fieldOne v.gradient)
    (W := fun n => differential (φ n)) (.of_forall (congrFun (slotArray_one _)))
      fun n => (S.test_arrays (φ n)).2.1
  have t₂ := S.length_tendsto (slotsTwo V) l₂ (U := fieldTwo (S.covL V (dX V v)))
    (W := fun n => cov S.riem.toSmoothMetric (differential (φ n)))
      (.of_forall (congrFun (slotArray_two _))) fun n => (S.test_arrays (φ n)).2.2
  have he (n : ℕ) : eLpNorm (length S.riem (function ⇑v.value - function ⇑(φ n))) 6
      (volumeMeasure S.riem) = eLpNorm (⇑v.value - ⇑(φ n)) 6 (volumeMeasure S.riem) :=
    eLpNorm_congr_norm_ae (.of_forall fun x =>
      (Real.norm_of_nonneg (length_nonneg _ _ _)).trans
        (length_function S.riem (⇑v.value - ⇑(φ n)) x))
  simp only [he] at t₀
  refine ⟨fun n => toTests (φ n), ?_⟩
  simp only [toTests_val]
  simpa only [add_zero] using (t₀.add t₁).add t₂

/-- Every coordinate class of functions belongs to `X_g(V)`. -/
theorem isX (v : Elliptic.X ℝ V) :
    IsX S.riem ⇑v.value (fieldOne v.gradient) (fieldTwo (S.covL V (dX V v))) := by
  have h₀ := (S.tendsto_slots (slotsZero V) (tendsto_const_nhds (x := v.value))).1
  have h₁ := (S.tendsto_slots (slotsOne V) (tendsto_const_nhds (x := v.gradient))).1
  have h₂ := (S.tendsto_slots (slotsTwo V) (tendsto_const_nhds (x := S.covL V (dX V v)))).1
  rw [← slotArray_function] at h₀
  rw [← slotArray_one] at h₁
  rw [← slotArray_two] at h₂
  exact ⟨⟨(Lp.memLp v.value).of_measure_le_smul ENNReal.ofReal_ne_top
    (volume_comparison S.riem S.one_le S.comparable).1,
      S.localSobolev_two (by norm_num) h₀ h₁ h₂ (S.weak_differential v) (S.weakCov (dX V v)),
      S.one_mem _, S.two_mem _, S.weak_differential v, S.weakCov (dX V v)⟩,
        S.approximation_leaf v⟩

omit [FiniteDimensional ℝ V] in
/-- A function in `L⁶` with a square integrable weak differential, in coordinates. -/
theorem exists_potential {v : X → V} {w : Field X V 1} (hv : MemLp v 6 (volumeMeasure S.riem))
    {F : X → Form V} (hw : ∀ᵐ x, w x = fieldOne F x) (h : WeakCov S.g (function v) w)
    [CompleteSpace V] : MemLp v 6 volume ∧ WeakGradient ⊤ v F := by
  refine ⟨hv.of_measure_le_smul ENNReal.ofReal_ne_top
    (volume_comparison S.riem S.one_le S.comparable).2, ?_⟩
  have hd := weakCov_function.mp (h.congr S.riem (.of_forall fun _ => rfl)
    ((ae_density S.riem).mpr hw)) ξ refl_chart
  have hi (i : Fin 3) : HasWeakDeriv volume ⊤ [axis i] v fun x => F x i :=
    ((hd i).congr EventuallyEq.rfl (.of_eq (funext fun y => entry_fieldOne F _ y)) :
      HasWeakDeriv volume ⊤ [axis i] _ _)
  exact ⟨(hi 0).source, hi⟩

/-- Every class of `Y_g(V)` is a coordinate class. In particular `Y_g(V) = X_g(V)`. -/
theorem exists_function {v : X → V} {w : Field X V 1} {h : Field X V 2} (hv : IsY S.riem v w h) :
    ∃ u : Elliptic.X ℝ V, v =ᵐ[volume] u.value ∧ (∀ᵐ x, w x = fieldOne u.gradient x) ∧
      ∀ᵐ x, h x = fieldTwo (S.covL V (dX V u)) x := by
  obtain ⟨F, h₁, h₂⟩ := S.exists_form ⟨hv.differential, hv.hessian, hv.weak_second⟩
  obtain ⟨h₀, hw⟩ := S.exists_potential hv.value h₁ hv.weak
  have hl {A : Type _} [NormedAddCommGroup A] (T : L2Field A) :
      LocallyIntegrableOn T (⊤ : Elliptic.Region) volume :=
    ((Lp.memLp T).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  obtain ⟨u, hu, hu₁, hu₂⟩ := Elliptic.X.exists_of_weak ℝ h₀ (Lp.memLp F.value)
    (Lp.memLp F.gradient) hw ((Elliptic.weak_hessian_eq hw (hl _) (hl _)).mpr F.weak)
  have he : dX V u = F := H1.ext (Lp.ext hu₁)
  refine ⟨u, hu.symm, ?_, ?_⟩
  · rw [← dX_value, he]
    exact h₁
  · rw [he]
    exact h₂

/-- The norm of any representative is the norm of the coordinate class. -/
theorem normX_eq {w : Field X V 1} {h : Field X V 2} {u : Elliptic.X ℝ V}
    (h₁ : ∀ᵐ x, w x = fieldOne u.gradient x) (h₂ : ∀ᵐ x, h x = fieldTwo (S.covL V (dX V u)) x) :
    Coulomb.normX S.riem w h = (S.normX V).size u := S.normH_eq (F := dX V u) h₁ h₂

end CoordinateLeaf
end Curvature.Coulomb
