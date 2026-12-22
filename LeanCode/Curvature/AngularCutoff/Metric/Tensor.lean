import Curvature.AngularCutoff.Metric.Basic
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The induced connection on a tensor product

For `st:fm135-1:regularized-norm`. A smooth section of the tensor product is
near each point a finite sum of products of smooth sections. The product rule
gives a derivative which does not depend on this sum, because its pairing with
any product of sections is determined by the two metric rules. The result is
again a compatible connection for the tensor inner product.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology TensorProduct
noncomputable section

namespace Curvature.AngularCutoff.Metric.Compatible

variable {𝕜 E H M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {V W : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace 𝕜 (W x)]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- A local expression as a finite sum of products of smooth sections. -/
structure Products (C : Compatible 𝕜 I V) (C' : Compatible 𝕜 I W)
    (T : ∀ x, V x ⊗[𝕜] W x) (p : M) where
  ι : Type
  [fin : Fintype ι]
  left : ι → ∀ x, V x
  right : ι → ∀ x, W x
  smooth_left : ∀ i, C.Smooth (left i) p
  smooth_right : ∀ i, C'.Smooth (right i) p
  near : ∀ᶠ x in 𝓝 p, T x = ∑ i, left i x ⊗ₜ[𝕜] right i x

attribute [instance] Products.fin

variable {C : Compatible 𝕜 I V} {C' : Compatible 𝕜 I W} {S T : ∀ x, V x ⊗[𝕜] W x} {p : M}

namespace Products

/-- The product rule applied to every term. -/
def value (P : Products C C' T p) (v : TangentSpace I p) : V p ⊗[𝕜] W p :=
  ∑ i, (C.D (P.left i) p v ⊗ₜ[𝕜] P.right i p + P.left i p ⊗ₜ[𝕜] C'.D (P.right i) p v)

def zero (C : Compatible 𝕜 I V) (C' : Compatible 𝕜 I W) (p : M) :
    Products C C' (fun _ => 0) p where
  ι := Empty
  left := Empty.elim
  right := Empty.elim
  smooth_left i := i.elim
  smooth_right i := i.elim
  near := .of_forall fun x => by simp

def single {Y : ∀ x, V x} {Z : ∀ x, W x} (hY : C.Smooth Y p) (hZ : C'.Smooth Z p) :
    Products C C' (fun x => Y x ⊗ₜ[𝕜] Z x) p where
  ι := Unit
  left _ := Y
  right _ := Z
  smooth_left _ := hY
  smooth_right _ := hZ
  near := .of_forall fun x => by simp

theorem single_value {Y : ∀ x, V x} {Z : ∀ x, W x} (hY : C.Smooth Y p) (hZ : C'.Smooth Z p)
    (v : TangentSpace I p) :
    (single hY hZ).value v = C.D Y p v ⊗ₜ[𝕜] Z p + Y p ⊗ₜ[𝕜] C'.D Z p v :=
  Fintype.sum_unique (ι := Unit) fun _ => C.D Y p v ⊗ₜ[𝕜] Z p + Y p ⊗ₜ[𝕜] C'.D Z p v

def add (P : Products C C' S p) (Q : Products C C' T p) :
    Products C C' (fun x => S x + T x) p where
  ι := P.ι ⊕ Q.ι
  left := Sum.elim P.left Q.left
  right := Sum.elim P.right Q.right
  smooth_left i := by
    cases i
    · exact P.smooth_left _
    · exact Q.smooth_left _
  smooth_right i := by
    cases i
    · exact P.smooth_right _
    · exact Q.smooth_right _
  near := by
    filter_upwards [P.near, Q.near] with x h h'
    rw [h, h', Fintype.sum_sum_type]
    rfl

def smul {f : M → 𝕜} (hf : Regular I f p) (P : Products C C' T p) :
    Products C C' (fun x => f x • T x) p where
  ι := P.ι
  left i x := f x • P.left i x
  right := P.right
  smooth_left i := C.smul hf (P.smooth_left i)
  smooth_right := P.smooth_right
  near := P.near.mono fun x h => by
    rw [h, Finset.smul_sum]
    simp only [TensorProduct.smul_tmul']

def congr (h : ∀ᶠ x in 𝓝 p, S x = T x) (P : Products C C' S p) : Products C C' T p where
  __ := P
  near := (h.and P.near).mono fun _ hx => hx.1.symm.trans hx.2

/-- The metric rule for two finite sums of products. -/
theorem metric (P : Products C C' S p) (Q : Products C C' T p) :
    Regular I (fun x => ⟪S x, T x⟫) p ∧ ∀ v : TangentSpace I p,
      rate I (fun x => ⟪S x, T x⟫) p v = ⟪P.value v, T p⟫ + ⟪S p, Q.value v⟫ := by
  let F (i : P.ι) (j : Q.ι) (x : M) : 𝕜 :=
    ⟪P.left i x, Q.left j x⟫ * ⟪P.right i x, Q.right j x⟫
  have hl (i j) := C.inner_smooth (P.smooth_left i) (Q.smooth_left j)
  have hr (i j) := C'.inner_smooth (P.smooth_right i) (Q.smooth_right j)
  have hF (i j) : Regular I (F i j) p := (hl i j).mul (hr i j)
  have hs (i : P.ι) (v : TangentSpace I p) := rate_sum Finset.univ (hF i) v
  have he : ∀ᶠ x in 𝓝 p, ⟪S x, T x⟫ = ∑ i, ∑ j, F i j x := by
    filter_upwards [P.near, Q.near] with x h h'
    rw [h, h', sum_inner]
    simp only [inner_sum, TensorProduct.inner_tmul, F]
  have ht (v : TangentSpace I p) := rate_sum Finset.univ (fun i => (hs i v).1) v
  refine ⟨(ht 0).1.congr_of_eventuallyEq he, fun v => ?_⟩
  rw [rate_congr he, (ht v).2]
  simp only [(hs _ v).2]
  rw [P.near.self_of_nhds, Q.near.self_of_nhds, value, value, sum_inner, sum_inner,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rate_mul (hl i j) (hr i j), C.inner_rate (P.smooth_left i) (Q.smooth_left j),
    C'.inner_rate (P.smooth_right i) (Q.smooth_right j)]
  simp only [inner_add_left, inner_add_right, TensorProduct.inner_tmul]
  ring

/-- The derivative does not depend on the finite sum. -/
theorem unique (P Q : Products C C' T p) (v : TangentSpace I p) : P.value v = Q.value v := by
  refine ext_inner_right 𝕜 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [inner_zero_right, inner_zero_right]
  | add s t hs ht => rw [inner_add_right, inner_add_right, hs, ht]
  | tmul y z =>
      obtain ⟨Y, hY, rfl⟩ := C.extend p y
      obtain ⟨Z, hZ, rfl⟩ := C'.extend p z
      exact add_right_cancel (((P.metric (single hY hZ)).2 v).symm.trans
        ((Q.metric (single hY hZ)).2 v))

end Products

open Classical in
/-- The induced connection on the tensor product. -/
def tensor (C : Compatible 𝕜 I V) (C' : Compatible 𝕜 I W) :
    Compatible 𝕜 I (fun x => V x ⊗[𝕜] W x) where
  Smooth T p := Nonempty (Products C C' T p)
  D T p v := if h : Nonempty (Products C C' T p) then h.some.value v else 0
  extend p t := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨_, ⟨.zero C C' p⟩, rfl⟩
    | add s t hs ht =>
        obtain ⟨S, ⟨P⟩, rfl⟩ := hs
        obtain ⟨T, ⟨Q⟩, rfl⟩ := ht
        exact ⟨_, ⟨P.add Q⟩, rfl⟩
    | tmul y z =>
        obtain ⟨Y, hY, rfl⟩ := C.extend p y
        obtain ⟨Z, hZ, rfl⟩ := C'.extend p z
        exact ⟨_, ⟨.single hY hZ⟩, rfl⟩
  congr h := fun ⟨P⟩ => ⟨P.congr h⟩
  add := fun ⟨P⟩ ⟨Q⟩ => ⟨P.add Q⟩
  smul hf := fun ⟨P⟩ => ⟨P.smul hf⟩
  inner_smooth := fun ⟨P⟩ ⟨Q⟩ => (P.metric Q).1
  inner_rate hS hT v := by
    rw [dif_pos hS, dif_pos hT]
    exact (hS.some.metric hT.some).2 v
  direction hT a b v w := by
    simp only [dif_pos hT, Products.value]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C.direction (hT.some.smooth_left i), C'.direction (hT.some.smooth_right i),
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_add,
      smul_add]
    abel

/-- Every local sum of products gives the same derivative. -/
theorem tensor_value (P : Products C C' T p) (v : TangentSpace I p) :
    (C.tensor C').D T p v = P.value v := by
  classical
  exact (dif_pos (⟨P⟩ : Nonempty (Products C C' T p))).trans (Products.unique _ _ v)

/-- The product rule. -/
theorem tensor_product {Y : ∀ x, V x} {Z : ∀ x, W x} (hY : C.Smooth Y p) (hZ : C'.Smooth Z p) :
    (C.tensor C').Smooth (fun x => Y x ⊗ₜ[𝕜] Z x) p ∧ ∀ v : TangentSpace I p,
      (C.tensor C').D (fun x => Y x ⊗ₜ[𝕜] Z x) p v =
        C.D Y p v ⊗ₜ[𝕜] Z p + Y p ⊗ₜ[𝕜] C'.D Z p v :=
  ⟨⟨.single hY hZ⟩, fun v => (tensor_value (.single hY hZ) v).trans
    (Products.single_value hY hZ v)⟩

end Curvature.AngularCutoff.Metric.Compatible
