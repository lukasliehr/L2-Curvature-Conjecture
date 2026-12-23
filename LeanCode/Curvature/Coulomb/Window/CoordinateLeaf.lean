import Curvature.Coulomb.Restart.Bochner
import Curvature.Coulomb.Window.DivergenceTrace
import Curvature.Coulomb.Window.EquivalentNorm
import Curvature.Coulomb.Window.GraphProducts
import Curvature.Coulomb.Window.WeakLimits

/-!
# A leaf with uniform coordinate bounds and its intrinsic norms

For Lemma `st:fd043-1:window-spaces`. A coordinate leaf is a metric on `ℝ³` comparable with the
Euclidean metric whose Christoffel symbols are bounded. On the coordinate class `H¹` of one-forms
the weak covariant derivative is the gradient minus the connection term, a bounded operator. The
intrinsic norms are equivalent to the coordinate norms with constants depending only on the
bounds.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open Elliptic (H1 Form L2Field)
open Window (EquivalentNorm slotL)
open Einstein.Iteration (productL2 productL2_ae)

local notation "I" => 𝓘(ℝ, X)

section Arrays

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The one-form with given Cartesian components. -/
def fieldOne (F : X → Form V) : Field X V 1 := ofEntries fun K x => F x (K 0)

/-- The tensor of rank two with given Cartesian components. -/
def fieldTwo (D : X → Form (Form V)) : Field X V 2 := ofEntries fun K x => D x (K 0) (K 1)

/-- Slots of rank one as a vector of values. -/
def slotsOne (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Form V →ₗᵢ[ℝ] Slots 1 V where
  toFun F := WithLp.toLp 2 fun K => F (K 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' F := by
    change ‖(WithLp.toLp 2 fun K : Fin 1 → Fin 3 => F (K 0) : Slots 1 V)‖ = _
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun K => rfl)

/-- Slots of rank two as a matrix of values. -/
def slotsTwo (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Form (Form V) →ₗᵢ[ℝ] Slots 2 V where
  toFun D := WithLp.toLp 2 fun K => D (K 0) (K 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' D := by
    change ‖(WithLp.toLp 2 fun K : Fin 2 → Fin 3 => D (K 0) (K 1) : Slots 2 V)‖ = _
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine congrArg Real.sqrt ?_
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ fun K => rfl

theorem slotArray_one (F : X → Form V) : slotArray (fieldOne F) = slotsOne V ∘ F :=
  funext fun x => PiLp.ext fun K => ofEntries_axis _ x K

theorem slotArray_two (D : X → Form (Form V)) : slotArray (fieldTwo D) = slotsTwo V ∘ D :=
  funext fun x => PiLp.ext fun K => ofEntries_axis _ x K

theorem slotArray_add {i : ℕ} (U W : Field X V i) (x : X) :
    slotArray (U + W) x = slotArray U x + slotArray W x := rfl

theorem fieldOne_add (F G : X → Form V) : fieldOne (F + G) = fieldOne F + fieldOne G :=
  funext fun x => field_ext fun K => by
    rw [Pi.add_apply, _root_.add_apply, fieldOne, fieldOne, fieldOne, ofEntries_axis,
      ofEntries_axis, ofEntries_axis]
    rfl

theorem fieldTwo_add (F G : X → Form (Form V)) : fieldTwo (F + G) = fieldTwo F + fieldTwo G :=
  funext fun x => field_ext fun K => by
    rw [Pi.add_apply, _root_.add_apply, fieldTwo, fieldTwo, fieldTwo, ofEntries_axis,
      ofEntries_axis, ofEntries_axis]
    rfl

theorem fieldOne_smul (c : ℝ) (F : X → Form V) : fieldOne (c • F) = c • fieldOne F :=
  funext fun x => field_ext fun K => by
    rw [Pi.smul_apply, _root_.smul_apply, fieldOne, fieldOne, ofEntries_axis,
      ofEntries_axis]
    rfl

theorem fieldTwo_smul (c : ℝ) (F : X → Form (Form V)) : fieldTwo (c • F) = c • fieldTwo F :=
  funext fun x => field_ext fun K => by
    rw [Pi.smul_apply, _root_.smul_apply, fieldTwo, fieldTwo, ofEntries_axis,
      ofEntries_axis]
    rfl

theorem fieldOne_congr {F G : X → Form V} (h : F =ᵐ[volume] G) :
    ∀ᵐ x, fieldOne F x = fieldOne G x := by
  filter_upwards [h] with x hx
  exact field_ext fun K => by rw [fieldOne, fieldOne, ofEntries_axis, ofEntries_axis, hx]

theorem fieldTwo_congr {F G : X → Form (Form V)} (h : F =ᵐ[volume] G) :
    ∀ᵐ x, fieldTwo F x = fieldTwo G x := by
  filter_upwards [h] with x hx
  exact field_ext fun K => by rw [fieldTwo, fieldTwo, ofEntries_axis, ofEntries_axis, hx]

end Arrays

section Instances

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

instance connectionNorm : NormedAddCommGroup (Form V →L[ℝ] Form (Form V)) :=
  ContinuousLinearMap.toNormedAddCommGroup

instance connectionSpace : NormedSpace ℝ (Form V →L[ℝ] Form (Form V)) :=
  ContinuousLinearMap.toNormedSpace

end Instances

/-- A metric on `ℝ³` with a comparison constant and a bound of its Christoffel symbols. -/
structure CoordinateLeaf where
  g : BilinearField I X
  riem : IsRiemannian I g
  ratio : ℝ
  one_le : 1 ≤ ratio
  comparable : Comparable g ratio
  bound : ℝ
  symbols : ∀ c i j y, |symbol g c i j y| ≤ bound

namespace CoordinateLeaf

variable (S : CoordinateLeaf) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem bound_nonneg : 0 ≤ S.bound := (abs_nonneg _).trans (S.symbols 0 0 0 0)

/-- The elementary map from the slot `c` to the entry `(i,j)`. -/
def unitMap (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (c i j : Fin 3) :
    Form V →L[ℝ] Form (Form V) :=
  (slotL (Form V) i).comp ((slotL V j).comp (PiLp.proj 2 (fun _ : Fin 3 => V) c))

/-- The connection term `(Γᶜᵢⱼ F_c)ᵢⱼ`. -/
def connection (x : X) : Form V →L[ℝ] Form (Form V) :=
  ∑ c, ∑ i, ∑ j, symbol S.g c i j x • unitMap V c i j

variable {V}

theorem unitMap_apply (c i j : Fin 3) (F : Form V) (k l : Fin 3) :
    unitMap V c i j F k l = if k = i ∧ l = j then F c else 0 := by
  change (Pi.single i (slotL V j (F c)) : Fin 3 → Form V) k l = _
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    change (Pi.single j (F c) : Fin 3 → V) l = _
    by_cases hl : l = j
    · subst hl
      rw [Pi.single_eq_same, if_pos ⟨rfl, rfl⟩]
    · rw [Pi.single_eq_of_ne hl, if_neg fun h => hl h.2]
  · rw [Pi.single_eq_of_ne hk, if_neg fun h => hk h.1]
    rfl

theorem connection_apply (x : X) (F : Form V) (i j : Fin 3) :
    S.connection V x F i j = ∑ c, symbol S.g c i j x • F c := by
  have he : S.connection V x F i j = ∑ c, ∑ k, ∑ l,
      symbol S.g c k l x • unitMap V c k l F i j := by
    simp only [connection, _root_.sum_apply, _root_.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
  rw [he]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j, unitMap_apply, if_pos ⟨rfl, rfl⟩]
  · intro l _ hl
    rw [unitMap_apply, if_neg fun h => hl h.2.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [unitMap_apply, if_neg fun h => hk h.1.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem unitMap_norm_le (c i j : Fin 3) : ‖unitMap V c i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F => ?_
  have h₁ (W : Type _) [NormedAddCommGroup W] [NormedSpace ℝ W] (i : Fin 3) (w : W) :
      ‖slotL W i w‖ = ‖w‖ := PiLp.norm_single 2 (fun _ : Fin 3 => W) i w
  change ‖slotL (Form V) i (slotL V j (F c))‖ ≤ 1 * ‖F‖
  rw [h₁, h₁, one_mul]
  exact PiLp.norm_apply_le F c

theorem connection_norm_le (x : X) : ‖S.connection V x‖ ≤ 27 * S.bound := by
  have h (c i j : Fin 3) : ‖symbol S.g c i j x • unitMap V c i j‖ ≤ S.bound := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unitMap_norm_le c i j)).trans (S.symbols c i j x)
  refine (norm_sum_le_of_le _ fun c _ => norm_sum_le_of_le _ fun i _ =>
    norm_sum_le_of_le _ fun j _ => h c i j).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem continuous_triple {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {P : Type*}
    [TopologicalSpace P] {s : Set P} {f : Fin 3 → Fin 3 → Fin 3 → P → ℝ}
    (hf : ∀ c i j, ContinuousOn (f c i j) s) (T : Fin 3 → Fin 3 → Fin 3 → A) :
    ContinuousOn (fun x => ∑ c, ∑ i, ∑ j, f c i j x • T c i j) s :=
  continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (hf c i j).smul continuousOn_const

theorem connection_continuous : Continuous (S.connection V) :=
  continuousOn_univ.mp (continuous_triple (A := Form V →L[ℝ] Form (Form V))
    (fun c i j => (symbol_smooth S.riem c i j).continuous.continuousOn) (unitMap V))

variable (V) in
/-- The connection term as a bounded continuous field of operators. -/
def connectionB : X →ᵇ (Form V →L[ℝ] Form (Form V)) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (S.connection V) S.connection_continuous
    (27 * S.bound) S.connection_norm_le

theorem connectionB_norm_le : ‖S.connectionB V‖ ≤ 27 * S.bound :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg (by norm_num) S.bound_nonneg) _

section Norms

variable [FiniteDimensional ℝ V]

/-- A field with square integrable Cartesian array is a class of the leaf. -/
theorem mem_of_array {i : ℕ} {U : Field X V i} {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hU : MemLp (slotArray U) p volume) : Mem S.riem p U := by
  have hc := norm_comparison S.riem S.one_le S.comparable (one_le_two.trans hp) U
  have hm : MemLp (slotArray U) p (volumeMeasure S.riem) := by
    exact hU.of_measure_le_smul ENNReal.ofReal_ne_top
      (volume_comparison S.riem S.one_le S.comparable).1
  refine ⟨fun χ hχ J => ?_, hc.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU.2)⟩
  have hl := Hilbert.ManifoldEnergy.chart_localL2 S.riem hχ hp (fun _ : ℕ => hm) hm (by
    simp only [sub_self, eLpNorm_zero]
    exact tendsto_const_nhds)
  have hL : LocalLimit ⟨χ.target, χ.open_target⟩ (fun _ : ℕ => slotArray U ∘ χ.symm)
      (slotArray U ∘ χ.symm) := ⟨hl, fun _ K hK hk => (hl K hK hk).1.1⟩
  have he := (hL.clm (entryMap_continuous hχ J)).tendsto.locallyIntegrable
  simp only [Function.comp_apply, entryMap_apply] at he
  exact he.aestronglyMeasurable

/-- The converse comparison. -/
theorem array_of_mem {i : ℕ} {U : Field X V i} {p : ℝ≥0∞} (hp : 1 ≤ p) (hU : Mem S.riem p U) :
    MemLp (slotArray U) p volume := by
  have hf := (norm_comparison S.riem S.one_le S.comparable hp U).2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU.finite)
  refine memLp_piLp_iff.mpr fun K => ⟨?_, (eLpNorm_mono fun x =>
    PiLp.norm_apply_le (slotArray U x) K).trans_lt hf⟩
  have := hU.borel _ refl_chart K
  rw [OpenPartialHomeomorph.refl_target, Measure.restrict_univ] at this
  exact this.congr (.of_eq (funext fun y => entry_refl U K y))

omit [FiniteDimensional ℝ V] in
theorem size_add_le {i : ℕ} {U W : Field X V i} {p : ℝ≥0∞} (hp : 1 ≤ p) (hU : Mem S.riem p U)
    (hW : Mem S.riem p W) : size S.riem p (U + W) ≤ size S.riem p U + size S.riem p W := by
  rw [size, size, size, ← ENNReal.toReal_add hU.finite.ne hW.finite.ne]
  refine ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hU.finite, hW.finite⟩).ne ?_
  refine (eLpNorm_mono_real fun x => ?_).trans (eLpNorm_add_le hU.memLp.1 hW.memLp.1 hp)
  exact (Real.norm_of_nonneg (length_nonneg S.riem (U + W) x)).trans_le
    (length_add_le S.riem U W x)

omit [FiniteDimensional ℝ V] in
theorem size_smul {i : ℕ} (c : ℝ) (U : Field X V i) (p : ℝ≥0∞) :
    size S.riem p (c • U) = |c| * size S.riem p U := by
  have he : length S.riem (c • U) = |c| • length S.riem U :=
    funext fun x => length_smul S.riem (fun _ => c) U x
  rw [size, he, eLpNorm_const_smul, ENNReal.toReal_mul, size, toReal_enorm, Real.norm_eq_abs,
    abs_abs]

omit [FiniteDimensional ℝ V] in
theorem size_congr {i : ℕ} {U W : Field X V i} (p : ℝ≥0∞) (h : ∀ᵐ x, U x = W x) :
    size S.riem p U = size S.riem p W := by
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [(ae_density S.riem).mpr h] with x hx
  rw [length_eq_sqrt, length_eq_sqrt]
  exact congrArg Real.sqrt (by
    change Sequence.Bundle.pair S.riem U U x = Sequence.Bundle.pair S.riem W W x
    rw [Sequence.Bundle.pair, Sequence.Bundle.pair, hx])

/-- The comparison constant of the norms of rank one and two. -/
def costs : ℝ := √S.ratio ^ 2 * S.ratio ^ (3/2:ℝ)

theorem one_le_costs : 1 ≤ S.costs :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Real.one_le_sqrt.mpr S.one_le))
    (Real.one_le_rpow S.one_le (by norm_num))

theorem array_size {i : ℕ} (hi : i ≤ 2) {U : Field X V i} {A : Type*} [NormedAddCommGroup A]
    (T : L2Field A) (h : ∀ᵐ x, ‖slotArray U x‖ = ‖T x‖) :
    ‖T‖ ≤ S.costs * size S.riem 2 U ∧ size S.riem 2 U ≤ S.costs * ‖T‖ := by
  have hc := norm_comparison S.riem S.one_le S.comparable one_le_two U
  have he : eLpNorm (slotArray U) 2 volume = eLpNorm T 2 volume := eLpNorm_congr_norm_ae h
  rw [he] at hc
  have hk : √S.ratio ^ i * S.ratio ^ (3/2:ℝ) ≤ S.costs := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (Real.one_le_sqrt.mpr S.one_le) hi)
      (Real.rpow_nonneg (zero_le_one.trans S.one_le) _)
  have hz : 0 ≤ √S.ratio ^ i * S.ratio ^ (3/2:ℝ) := mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (Real.rpow_nonneg (zero_le_one.trans S.one_le) _)
  have hf : eLpNorm (length S.riem U) 2 (volumeMeasure S.riem) ≠ ⊤ :=
    (hc.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp T).2)).ne
  rw [Lp.norm_def, size]
  constructor
  · have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hc.2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hz] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg)
  · have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp T).2.ne) hc.1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hz] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg)

theorem one_mem (F : L2Field (Form V)) : Mem S.riem 2 (fieldOne F) :=
  S.mem_of_array le_rfl (by
    rw [slotArray_one]
    exact (slotsOne V).toContinuousLinearMap.comp_memLp' (Lp.memLp F))

theorem two_mem (D : L2Field (Form (Form V))) : Mem S.riem 2 (fieldTwo D) :=
  S.mem_of_array le_rfl (by
    rw [slotArray_two]
    exact (slotsTwo V).toContinuousLinearMap.comp_memLp' (Lp.memLp D))

theorem one_size (F : L2Field (Form V)) : ‖F‖ ≤ S.costs * size S.riem 2 (fieldOne F) ∧
    size S.riem 2 (fieldOne F) ≤ S.costs * ‖F‖ :=
  S.array_size one_le_two F (.of_forall fun x => by
    rw [slotArray_one]
    exact (slotsOne V).norm_map _)

theorem two_size (D : L2Field (Form (Form V))) : ‖D‖ ≤ S.costs * size S.riem 2 (fieldTwo D) ∧
    size S.riem 2 (fieldTwo D) ≤ S.costs * ‖D‖ :=
  S.array_size le_rfl D (.of_forall fun x => by
    rw [slotArray_two]
    exact (slotsTwo V).norm_map _)

variable (V) in
/-- The intrinsic `L²` norm of one-forms on the coordinate space. -/
def normOne : EquivalentNorm (L2Field (Form V)) where
  size F := size S.riem 2 (fieldOne F)
  add_le F G := by
    refine (S.size_congr 2 (fieldOne_congr (Lp.coeFn_add F G))).trans_le ?_
    rw [fieldOne_add]
    exact S.size_add_le one_le_two (S.one_mem F) (S.one_mem G)
  smul c F := by
    refine (S.size_congr 2 (fieldOne_congr (Lp.coeFn_smul c F))).trans ?_
    rw [fieldOne_smul]
    exact S.size_smul c _ 2
  const := S.costs
  one_le := S.one_le_costs
  lower F := (S.one_size F).1
  upper F := (S.one_size F).2

variable (V) in
/-- The intrinsic `L²` norm of tensors of rank two on the coordinate space. -/
def normTwo : EquivalentNorm (L2Field (Form (Form V))) where
  size D := size S.riem 2 (fieldTwo D)
  add_le F G := by
    refine (S.size_congr 2 (fieldTwo_congr (Lp.coeFn_add F G))).trans_le ?_
    rw [fieldTwo_add]
    exact S.size_add_le one_le_two (S.two_mem F) (S.two_mem G)
  smul c F := by
    refine (S.size_congr 2 (fieldTwo_congr (Lp.coeFn_smul c F))).trans ?_
    rw [fieldTwo_smul]
    exact S.size_smul c _ 2
  const := S.costs
  one_le := S.one_le_costs
  lower D := (S.two_size D).1
  upper D := (S.two_size D).2

end Norms
end CoordinateLeaf
end Curvature.Coulomb
