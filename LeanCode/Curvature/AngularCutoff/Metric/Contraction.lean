import Curvature.AngularCutoff.Metric.Tensor
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Dual connections, pairings and contractions

For `st:fm135-1:regularized-norm`. The metric identifies a vector with a
functional, conjugate linearly in the Hermitian case, and this identification
carries the connection to the dual connection. A linear bundle map is parallel
when it commutes with the derivatives. This is tested on products of sections,
which gives the contraction of a dual pair in the presence of other slots, the
metric contraction and the rearrangement of tensor factors.
-/

open Filter Set Manifold InnerProductSpace
open scoped ContDiff Manifold Topology TensorProduct
noncomputable section

namespace Curvature.AngularCutoff.Metric

/-- The metric on the dual space for which the Riesz map is conjugate unitary. -/
abbrev dualInner (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [CompleteSpace X] : InnerProductSpace 𝕜 (StrongDual 𝕜 X) where
  inner l m := inner 𝕜 ((toDual 𝕜 X).symm m) ((toDual 𝕜 X).symm l)
  norm_sq_eq_re_inner l := by
    rw [← norm_sq_eq_re_inner, LinearIsometryEquiv.norm_map]
  conj_inner_symm l m := inner_conj_symm _ _
  add_left l m k := by rw [map_add, inner_add_right]
  smul_left l m c := by rw [LinearIsometryEquiv.map_smulₛₗ, inner_smul_right]

attribute [local instance] dualInner

variable {𝕜 E H M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {V W U : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace 𝕜 (W x)]
    [∀ x, NormedAddCommGroup (U x)] [∀ x, InnerProductSpace 𝕜 (U x)] {p : M}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem rate_conj {f : M → 𝕜} (hf : Regular I f p) (v : TangentSpace I p) :
    Regular I (fun x => (starRingEnd 𝕜) (f x)) p ∧
      rate I (fun x => (starRingEnd 𝕜) (f x)) p v = (starRingEnd 𝕜) (rate I f p v) := by
  let L : 𝕜 →L[ℝ] 𝕜 := (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap
  refine ⟨L.contDiff.comp_contMDiffAt hf, ?_⟩
  have h := mfderiv_comp_apply p L.differentiableAt.mdifferentiableAt hf.differentiable v
  rw [mfderiv_eq_fderiv, L.fderiv] at h
  exact h

namespace Compatible

variable (C : Compatible 𝕜 I V) (C' : Compatible 𝕜 I W) (C'' : Compatible 𝕜 I U)

/-- Scalar functions with their ordinary derivative. -/
def scalar (𝕜 : Type*) [RCLike 𝕜] (I : ModelWithCorners ℝ E H) :
    Compatible 𝕜 I (fun _ : M => 𝕜) where
  Smooth f p := Regular I f p
  D f p v := rate I f p v
  extend _ y := ⟨fun _ => y, contMDiffAt_const, rfl⟩
  congr h hf := hf.congr_of_eventuallyEq (h.mono fun _ hx => hx.symm)
  add hf hg := hf.add hg
  smul hf hg := hf.mul hg
  inner_smooth hf hg := hg.mul (rate_conj hf 0).1
  inner_rate hf hg v := by
    refine (rate_mul hg (rate_conj hf v).1 v).trans ?_
    rw [(rate_conj hf v).2, add_comm]
    rfl
  direction _ a b v w := by
    change mvfderiv I _ _ _ = _
    rw [map_add, map_smul, map_smul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]
    rfl

section Dual
variable [∀ x, CompleteSpace (V x)]

/-- The dual connection. A functional is smooth when its Riesz vector is. -/
def dual : Compatible 𝕜 I (fun x => StrongDual 𝕜 (V x)) where
  Smooth l p := C.Smooth (fun x => (toDual 𝕜 (V x)).symm (l x)) p
  D l p v := toDual 𝕜 (V p) (C.D (fun x => (toDual 𝕜 (V x)).symm (l x)) p v)
  extend p l := by
    obtain ⟨Y, hY, he⟩ := C.extend p ((toDual 𝕜 (V p)).symm l)
    refine ⟨fun x => toDual 𝕜 (V x) (Y x), ?_, ?_⟩
    · simpa only [LinearIsometryEquiv.symm_apply_apply] using hY
    · change toDual 𝕜 (V p) (Y p) = l
      rw [he, LinearIsometryEquiv.apply_symm_apply]
  congr h hl := C.congr (h.mono fun x hx => congrArg (toDual 𝕜 (V x)).symm hx) hl
  add hl hm := by simpa only [map_add] using C.add hl hm
  smul hf hl := by
    simpa only [LinearIsometryEquiv.map_smulₛₗ] using C.smul (rate_conj hf 0).1 hl
  inner_smooth hl hm := C.inner_smooth hm hl
  inner_rate hl hm v := by
    refine (C.inner_rate hm hl v).trans ?_
    rw [add_comm]
    change _ = inner 𝕜 ((toDual 𝕜 (V _)).symm _) ((toDual 𝕜 (V _)).symm _) +
      inner 𝕜 ((toDual 𝕜 (V _)).symm _) ((toDual 𝕜 (V _)).symm _)
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  direction hl a b v w := by
    rw [C.direction hl, map_add, LinearIsometryEquiv.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ,
      RCLike.conj_ofReal, RCLike.conj_ofReal]

variable {C}

/-- The Riesz map carries the connection to the dual connection. In the
Hermitian case it is the linear identification of the conjugate bundle. -/
theorem riesz {Y : ∀ x, V x} (hY : C.Smooth Y p) :
    C.dual.Smooth (fun x => toDual 𝕜 (V x) (Y x)) p ∧ ∀ v : TangentSpace I p,
      C.dual.D (fun x => toDual 𝕜 (V x) (Y x)) p v = toDual 𝕜 (V p) (C.D Y p v) := by
  have he : (fun x => (toDual 𝕜 (V x)).symm (toDual 𝕜 (V x) (Y x))) = Y :=
    funext fun x => LinearIsometryEquiv.symm_apply_apply _ _
  constructor
  · change C.Smooth (fun x => (toDual 𝕜 (V x)).symm (toDual 𝕜 (V x) (Y x))) p
    rwa [he]
  · intro v
    change toDual 𝕜 (V p) (C.D (fun x => (toDual 𝕜 (V x)).symm (toDual 𝕜 (V x) (Y x))) p v) = _
    rw [he]

/-- The defining rule of the dual connection. -/
theorem dual_rule {l : ∀ x, StrongDual 𝕜 (V x)} {Y : ∀ x, V x} (hl : C.dual.Smooth l p)
    (hY : C.Smooth Y p) : Regular I (fun x => l x (Y x)) p ∧ ∀ v : TangentSpace I p,
      rate I (fun x => l x (Y x)) p v = C.dual.D l p v (Y p) + l p (C.D Y p v) := by
  have he : (fun x => l x (Y x)) = fun x => ⟪(toDual 𝕜 (V x)).symm (l x), Y x⟫ :=
    funext fun x => toDual_symm_apply.symm
  rw [he]
  refine ⟨C.inner_smooth hl hY, fun v => (C.inner_rate hl hY v).trans ?_⟩
  rw [toDual_symm_apply]
  rfl

theorem dual_unique {l : ∀ x, StrongDual 𝕜 (V x)} (hl : C.dual.Smooth l p)
    {v : TangentSpace I p} {m : StrongDual 𝕜 (V p)} (hm : ∀ Y, C.Smooth Y p →
      rate I (fun x => l x (Y x)) p v = m (Y p) + l p (C.D Y p v)) : m = C.dual.D l p v := by
  ext y
  obtain ⟨Y, hY, rfl⟩ := C.extend p y
  exact add_right_cancel ((hm Y hY).symm.trans ((dual_rule hl hY).2 v))

end Dual

/-- A linear bundle map which preserves smooth sections and commutes with the
two covariant derivatives. -/
structure Parallel (Φ : ∀ x, V x →ₗ[𝕜] W x) : Prop where
  smooth : ∀ {Y : ∀ x, V x} {p : M}, C.Smooth Y p → C'.Smooth (fun x => Φ x (Y x)) p
  rate : ∀ {Y : ∀ x, V x} {p : M}, C.Smooth Y p → ∀ v : TangentSpace I p,
    C'.D (fun x => Φ x (Y x)) p v = Φ p (C.D Y p v)

variable {C C' C''}

/-- It suffices to test a map from a tensor product on products of sections. -/
theorem parallel_products {Φ : ∀ x, V x ⊗[𝕜] W x →ₗ[𝕜] U x}
    (h : ∀ {Y : ∀ x, V x} {Z : ∀ x, W x} {p : M}, C.Smooth Y p → C'.Smooth Z p →
      C''.Smooth (fun x => Φ x (Y x ⊗ₜ[𝕜] Z x)) p ∧ ∀ v : TangentSpace I p,
        C''.D (fun x => Φ x (Y x ⊗ₜ[𝕜] Z x)) p v =
          Φ p (C.D Y p v ⊗ₜ[𝕜] Z p + Y p ⊗ₜ[𝕜] C'.D Z p v)) :
    Parallel (C.tensor C') C'' Φ := by
  have key {T : ∀ x, V x ⊗[𝕜] W x} {p : M} (P : Products C C' T p) :
      C''.Smooth (fun x => Φ x (T x)) p ∧ ∀ v : TangentSpace I p,
        C''.D (fun x => Φ x (T x)) p v = Φ p (P.value v) := by
    have hs (v : TangentSpace I p) := C''.sum Finset.univ
      (fun i => (h (P.smooth_left i) (P.smooth_right i)).1) v
    have he : ∀ᶠ x in 𝓝 p, ∑ i, Φ x (P.left i x ⊗ₜ[𝕜] P.right i x) = Φ x (T x) :=
      P.near.mono fun x hx => by rw [hx, map_sum]
    refine ⟨C''.congr he (hs 0).1, fun v => ?_⟩
    rw [← C''.D_congr he (hs v).1, (hs v).2, Products.value, map_sum]
    exact Finset.sum_congr rfl fun i _ => (h (P.smooth_left i) (P.smooth_right i)).2 v
  exact ⟨fun ⟨P⟩ => (key P).1, fun {T p} hT v => by
    obtain ⟨P⟩ := hT
    rw [(key P).2, tensor_value P]⟩

/-- Contraction of a dual pair. -/
def evaluation (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] :
    StrongDual 𝕜 X ⊗[𝕜] X →ₗ[𝕜] 𝕜 :=
  TensorProduct.lift (ContinuousLinearMap.coeLM 𝕜)

@[simp] theorem evaluation_tmul {X : Type*} [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (l : StrongDual 𝕜 X) (y : X) : evaluation 𝕜 X (l ⊗ₜ[𝕜] y) = l y := rfl

/-- Contraction of the first two slots, leaving a tensor in the others. -/
def contract (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] :
    (StrongDual 𝕜 X ⊗[𝕜] X) ⊗[𝕜] Y →ₗ[𝕜] Y :=
  TensorProduct.lift ((LinearMap.lsmul 𝕜 Y).comp (evaluation 𝕜 X))

/-- The metric contraction of two real slots. -/
def trace (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : X ⊗[ℝ] X →ₗ[ℝ] ℝ :=
  TensorProduct.lift (innerₗ X)

/-- The metric contraction of two real slots, leaving a tensor in the others. -/
def traceRest (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] : (X ⊗[ℝ] X) ⊗[ℝ] Y →ₗ[ℝ] Y :=
  TensorProduct.lift ((LinearMap.lsmul ℝ Y).comp (trace X))

section Dual
variable [∀ x, CompleteSpace (V x)]

theorem evaluation_parallel :
    Parallel (C.dual.tensor C) (scalar 𝕜 I) (fun x => evaluation 𝕜 (V x)) := by
  refine parallel_products fun hl hY => ⟨(dual_rule hl hY).1, fun v => ?_⟩
  rw [map_add, evaluation_tmul, evaluation_tmul]
  exact (dual_rule hl hY).2 v

/-- The contraction rule in the presence of further slots. -/
theorem contract_parallel :
    Parallel ((C.dual.tensor C).tensor C') C' (fun x => contract 𝕜 (V x) (W x)) := by
  refine parallel_products fun {S Z p} hS hZ => ?_
  have hc := (evaluation_parallel (C := C)).smooth hS
  refine ⟨C'.smul hc hZ, fun v => (C'.D_smul hc hZ v).trans ?_⟩
  rw [map_add]
  exact congrArg (fun c : 𝕜 => c • Z p + evaluation 𝕜 (V p) (S p) • C'.D Z p v)
    ((evaluation_parallel (C := C)).rate hS v)

end Dual

theorem swap_parallel : Parallel (C.tensor C') (C'.tensor C)
    (fun x => (TensorProduct.comm 𝕜 (V x) (W x)).toLinearMap) :=
  parallel_products fun hY hZ => ⟨(tensor_product hZ hY).1, fun v => by
    refine ((tensor_product hZ hY).2 v).trans ?_
    rw [map_add, add_comm]
    rfl⟩

theorem assoc_parallel : Parallel ((C.tensor C').tensor C'') (C.tensor (C'.tensor C''))
    (fun x => (TensorProduct.assoc 𝕜 (V x) (W x) (U x)).toLinearMap) := by
  refine parallel_products fun {S X p} hS hX => ?_
  obtain ⟨P⟩ := hS
  let Q : Products C (C'.tensor C'')
      (fun x => TensorProduct.assoc 𝕜 (V x) (W x) (U x) (S x ⊗ₜ[𝕜] X x)) p :=
    { ι := P.ι
      left := P.left
      right := fun i x => P.right i x ⊗ₜ[𝕜] X x
      smooth_left := P.smooth_left
      smooth_right := fun i => (tensor_product (P.smooth_right i) hX).1
      near := P.near.mono fun x hx => by
        rw [hx, TensorProduct.sum_tmul, map_sum]
        rfl }
  refine ⟨⟨Q⟩, fun v => (tensor_value Q v).trans ?_⟩
  rw [tensor_value P, P.near.self_of_nhds, map_add, Products.value, Products.value,
    TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(tensor_product (P.smooth_right i) hX).2 v, TensorProduct.add_tmul, map_add,
    TensorProduct.tmul_add, ← add_assoc]
  rfl

end Compatible

section Real
variable {V W : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    {C : Compatible ℝ I V} {C' : Compatible ℝ I W}

/-- The metric contraction rule for two real slots. -/
theorem trace_parallel :
    Compatible.Parallel (C.tensor C) (.scalar ℝ I) (fun x => Compatible.trace (V x)) := by
  refine Compatible.parallel_products fun hY hZ => ⟨C.inner_smooth hY hZ, fun v => ?_⟩
  rw [map_add]
  exact C.inner_rate hY hZ v

theorem traceRest_parallel : Compatible.Parallel ((C.tensor C).tensor C') C'
    (fun x => Compatible.traceRest (V x) (W x)) := by
  refine Compatible.parallel_products fun {S Z p} hS hZ => ?_
  have hc := (trace_parallel (C := C)).smooth hS
  refine ⟨C'.smul hc hZ, fun v => (C'.D_smul hc hZ v).trans ?_⟩
  rw [map_add]
  exact congrArg (fun c : ℝ => c • Z p + Compatible.trace (V p) (S p) • C'.D Z p v)
    ((trace_parallel (C := C)).rate hS v)

end Real
end Curvature.AngularCutoff.Metric
