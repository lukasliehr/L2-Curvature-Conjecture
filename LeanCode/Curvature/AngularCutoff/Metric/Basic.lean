import Curvature.AngularCutoff.Metric.Scalar
import Curvature.Optical.RegularizedLength

/-!
# Smooth sections of a metric bundle with a compatible connection

For `st:fm135-1:regularized-norm`. The structure `Compatible` records the
smooth sections near each point, the covariant derivative and the metric rule,
over the real or the complex numbers. Testing with sections through a given
vector shows that the metric rule determines the derivative, so its locality,
sum and product rules follow. Real metric bundles and Hermitian bundles are
examples, and tensor products and duals are constructed from them.
-/

open Filter Set Manifold Bundle FiberBundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.AngularCutoff.Metric

variable {𝕜 E H M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth sections and a connection compatible with a real inner product or a
Hermitian metric. The derivative is used only at points where the section is
smooth. -/
structure Compatible (𝕜 : Type*) [RCLike 𝕜] (I : ModelWithCorners ℝ E H) (V : M → Type*)
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)] where
  Smooth : (∀ x, V x) → M → Prop
  D : (∀ x, V x) → ∀ p : M, TangentSpace I p → V p
  extend : ∀ (p : M) (y : V p), ∃ Y, Smooth Y p ∧ Y p = y
  congr : ∀ {Y Z : ∀ x, V x} {p : M}, (∀ᶠ x in 𝓝 p, Y x = Z x) → Smooth Y p → Smooth Z p
  add : ∀ {Y Z : ∀ x, V x} {p : M}, Smooth Y p → Smooth Z p → Smooth (fun x => Y x + Z x) p
  smul : ∀ {f : M → 𝕜} {Y : ∀ x, V x} {p : M}, Regular I f p → Smooth Y p →
    Smooth (fun x => f x • Y x) p
  inner_smooth : ∀ {Y Z : ∀ x, V x} {p : M}, Smooth Y p → Smooth Z p →
    Regular I (fun x => inner 𝕜 (Y x) (Z x)) p
  inner_rate : ∀ {Y Z : ∀ x, V x} {p : M}, Smooth Y p → Smooth Z p → ∀ v : TangentSpace I p,
    rate I (fun x => inner 𝕜 (Y x) (Z x)) p v = inner 𝕜 (D Y p v) (Z p) + inner 𝕜 (Y p) (D Z p v)
  direction : ∀ {Y : ∀ x, V x} {p : M}, Smooth Y p → ∀ (a b : ℝ) (v w : TangentSpace I p),
    D Y p (a • v + b • w) = (a : 𝕜) • D Y p v + (b : 𝕜) • D Y p w

namespace Compatible

variable {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]
    (C : Compatible 𝕜 I V) {Y Z : ∀ x, V x} {p : M}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem test {a b : V p} (h : ∀ Z, C.Smooth Z p → ⟪Z p, a⟫ = ⟪Z p, b⟫) : a = b := by
  refine ext_inner_left 𝕜 fun z => ?_
  obtain ⟨Z, hZ, rfl⟩ := C.extend p z
  exact h Z hZ

theorem inner_D (hZ : C.Smooth Z p) (hY : C.Smooth Y p) (v : TangentSpace I p) :
    ⟪Z p, C.D Y p v⟫ = rate I (fun x => ⟪Z x, Y x⟫) p v - ⟪C.D Z p v, Y p⟫ := by
  rw [C.inner_rate hZ hY, add_sub_cancel_left]

theorem D_congr (h : ∀ᶠ x in 𝓝 p, Y x = Z x) (hY : C.Smooth Y p) (v : TangentSpace I p) :
    C.D Y p v = C.D Z p v := by
  refine C.test fun W hW => ?_
  rw [C.inner_D hW hY, C.inner_D hW (C.congr h hY), h.self_of_nhds,
    rate_congr (h.mono fun x hx => congrArg (fun y => ⟪W x, y⟫) hx)]

theorem D_add (hY : C.Smooth Y p) (hZ : C.Smooth Z p) (v : TangentSpace I p) :
    C.D (fun x => Y x + Z x) p v = C.D Y p v + C.D Z p v := by
  refine C.test fun W hW => ?_
  rw [C.inner_D hW (C.add hY hZ)]
  simp only [inner_add_right]
  rw [C.inner_D hW hY, C.inner_D hW hZ, rate_add (C.inner_smooth hW hY) (C.inner_smooth hW hZ)]
  ring

theorem D_smul {f : M → 𝕜} (hf : Regular I f p) (hY : C.Smooth Y p) (v : TangentSpace I p) :
    C.D (fun x => f x • Y x) p v = rate I f p v • Y p + f p • C.D Y p v := by
  refine C.test fun W hW => ?_
  rw [C.inner_D hW (C.smul hf hY)]
  simp only [inner_add_right, inner_smul_right]
  rw [C.inner_D hW hY, rate_mul hf (C.inner_smooth hW hY)]
  ring

theorem zero (p : M) : C.Smooth (fun _ => 0) p := by
  obtain ⟨Y, hY, -⟩ := C.extend p 0
  simpa only [zero_smul] using C.smul (f := fun _ => 0) contMDiffAt_const hY

theorem D_zero (v : TangentSpace I p) : C.D (fun _ => 0) p v = 0 := by
  have h := C.D_add (C.zero p) (C.zero p) v
  simpa only [add_zero, left_eq_add] using h

theorem sum {ι : Type*} (s : Finset ι) {Y : ι → ∀ x, V x} (hY : ∀ i, C.Smooth (Y i) p)
    (v : TangentSpace I p) :
    C.Smooth (fun x => ∑ i ∈ s, Y i x) p ∧
      C.D (fun x => ∑ i ∈ s, Y i x) p v = ∑ i ∈ s, C.D (Y i) p v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨C.zero p, C.D_zero v⟩
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨C.add (hY i) ih.1, by rw [C.D_add (hY i) ih.1, ih.2]⟩

end Compatible

section Examples

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)] [∀ x, NormedAddCommGroup (V x)]
local notation "B" => I.prod 𝓘(ℝ, A)

/-- A smooth real metric bundle with a compatible connection. -/
def ofReal [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle A V] [VectorBundle ℝ A V]
    [ContMDiffVectorBundle ∞ A V I] [IsContMDiffRiemannianBundle I ∞ A V]
    (D : CovariantDerivative I A V) (hD : D.IsMetricCompatible) : Compatible ℝ I V where
  Smooth Y p := ContMDiffAt I B ∞ (T% Y) p
  D Y p v := D Y p v
  extend p y := ⟨FiberBundle.extend A y, contMDiffAt_extend I A y, extend_apply_self _ _⟩
  congr h hY := hY.congr_of_eventuallyEq (h.mono fun x hx => congrArg (TotalSpace.mk' A x) hx.symm)
  add hY hZ := ContMDiffAt.add_section hY hZ
  smul hf hY := ContMDiffAt.smul_section hf hY
  inner_smooth hY hZ := ContMDiffAt.inner_bundle hY hZ
  inner_rate hY hZ v := Optical.Lapse.metric_pairing hD (hY.mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp)) v
  direction _ a b v w := by simp

attribute [local instance] InnerProductSpace.complexToReal

/-- A smooth Hermitian bundle on its underlying real bundle. Multiplication by
`i` preserves smooth sections and the connection satisfies the complex metric
rule. -/
def ofHermitian [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle A V] [VectorBundle ℝ A V]
    [ContMDiffVectorBundle ∞ A V I] [IsContMDiffRiemannianBundle I ∞ A V]
    (D : CovariantDerivative I A V)
    (hi : ∀ (Y : ∀ x, V x) (p : M), ContMDiffAt I B ∞ (T% Y) p →
      ContMDiffAt I B ∞ (T% fun x => Complex.I • Y x) p)
    (hD : ∀ (Y Z : ∀ x, V x) (p : M), ContMDiffAt I B ∞ (T% Y) p → ContMDiffAt I B ∞ (T% Z) p →
      ∀ v : TangentSpace I p, rate I (fun x => inner ℂ (Y x) (Z x)) p v =
        inner ℂ (D Y p v) (Z p) + inner ℂ (Y p) (D Z p v)) : Compatible ℂ I V where
  Smooth Y p := ContMDiffAt I B ∞ (T% Y) p
  D Y p v := D Y p v
  extend p y := ⟨FiberBundle.extend A y, contMDiffAt_extend I A y, extend_apply_self _ _⟩
  congr h hY := hY.congr_of_eventuallyEq (h.mono fun x hx => congrArg (TotalSpace.mk' A x) hx.symm)
  add hY hZ := ContMDiffAt.add_section hY hZ
  smul {f Y p} hf hY := by
    have hr : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => (f x).re) p :=
      Complex.reCLM.contDiff.comp_contMDiffAt hf
    have hm : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => (f x).im) p :=
      Complex.imCLM.contDiff.comp_contMDiffAt hf
    refine ((hr.smul_section hY).add_section (hm.smul_section (hi Y p hY))).congr_of_eventuallyEq
      (.of_forall fun x => congrArg (TotalSpace.mk' A x) ?_)
    change f x • Y x = (f x).re • Y x + (f x).im • Complex.I • Y x
    conv_lhs => rw [← Complex.re_add_im (f x), add_smul, mul_smul]
    rfl
  inner_smooth {Y Z p} hY hZ := by
    have hr : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => inner ℝ (Y x) (Z x)) p := hY.inner_bundle hZ
    have hm : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => inner ℝ (Complex.I • Y x) (Z x)) p :=
      (hi Y p hY).inner_bundle hZ
    refine ((Complex.ofRealCLM.contDiff.comp_contMDiffAt hr).add
      (Regular.mul (Complex.ofRealCLM.contDiff.comp_contMDiffAt hm)
        (contMDiffAt_const (c := Complex.I)))).congr_of_eventuallyEq (.of_forall fun x => ?_)
    change inner ℂ (Y x) (Z x) = ((inner ℂ (Y x) (Z x)).re : ℂ) +
      ((inner ℂ (Complex.I • Y x) (Z x)).re : ℂ) * Complex.I
    conv_lhs => rw [← Complex.re_add_im (inner ℂ (Y x) (Z x))]
    rw [inner_smul_left]
    simp
  inner_rate hY hZ v := hD _ _ _ hY hZ v
  direction _ a b v w := by
    rw [map_add, map_smul, map_smul]
    rfl

end Examples

end Curvature.AngularCutoff.Metric
