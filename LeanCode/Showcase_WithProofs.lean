import Mathlib
import Curvature.Showcase.Result.BoundedCurvature
import Curvature.Showcase.Result.GivenDevelopment

/-!
# The bounded `L²` curvature theorem

This file states the bounded `L²` curvature theorem for the Einstein vacuum equations `Ric(𝐠) = 0`,
conjectured by Klainerman and proved by Klainerman, Rodnianski and Szeftel (arXiv:1204.1767). Let
`g` be the metric and `k` the second fundamental form of the initial slice. The theorem says that
the time of existence of a smooth solution and the `L²` norm of its curvature are controlled by the
`L²` norms of `Ric(g)` and `∇k` and by a lower bound on the volume radius. The two results are at
the end of the file.

* `bounded_L2_curvature`: a solution exists up to a time that only depends on these bounds. It
  satisfies the estimates and is unique.
* `bounds_on_given_development`: every given solution satisfies the same estimates, up to such a
  time and as long as it exists. The main theorem of the paper has this form.

Data and solutions are smooth, with one asymptotically flat end. The paper reads the conjecture in
the same way: the `L²` bounds decide how long a smooth solution can be continued (Remark 1.2). The
theorems do not assert existence for rough data that only satisfy the `L²` bounds.

The file only imports mathlib and uses its manifolds, Riemannian metrics and integrals. Curvature
and covariant derivatives are defined below by the usual coordinate formulas.

* **Tensors** are given by their components in a chart. The length and the covariant derivatives of
  a tensor at a point `x` do not depend on the chart. They are computed in the chart `chartAt E3 x`
  of the atlas.
* **The spacetime** is `[0,T] × S` with `𝐠 = -n² dt² + g t`. The slices `{t} × S` are the leaves of
  a maximal foliation, `n` is the lapse, and the curves `t ↦ (t, x)` are orthogonal to the slices.
  Every solution with a complete maximal foliation by Cauchy hypersurfaces has this form.
* **Norms and integrals** take values in `[0,∞]`, written `ℝ≥0∞`, and `⊤` is `∞`. The type of
  nonnegative reals is `ℝ≥0`, and `.ofReal r` is the real number `r ≥ 0` as an element of `[0,∞]`.
-/

open Set Filter MeasureTheory Manifold Bundle
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundedL2Curvature

/-! ## Tensor calculus in coordinates -/

/-- A Riemannian or Lorentzian metric in coordinates: the domain `U` of the coordinates, the
coordinate directions `e i`, and the matrix `g x` of the components `gᵢⱼ` at the point `x`. -/
structure LocalMetric (ι V : Type*) where
  U : Set V
  e : ι → V
  g : V → Matrix ι ι ℝ

namespace LocalMetric

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}
  (P : LocalMetric ι V)

/-- The partial derivative `∂ᵢ f`, taken from inside `U` at the boundary of `U`. -/
def d (i : ι) (f : V → ℝ) (x : V) : ℝ := fderivWithin ℝ f P.U x (P.e i)

/-- The Christoffel symbols `Γᵐᵢⱼ = ½ ∑ₗ gᵐˡ (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ - ∂ₗ gᵢⱼ)`. -/
def Γ (m i j : ι) (x : V) : ℝ :=
  1 / 2 * ∑ l, (P.g x)⁻¹ m l *
    (P.d i (fun y => P.g y j l) x + P.d j (fun y => P.g y i l) x - P.d l (fun y => P.g y i j) x)

/-- The Riemann curvature `Rᵐₗᵢⱼ = ∂ᵢ Γᵐⱼₗ - ∂ⱼ Γᵐᵢₗ + ∑ₐ (Γᵐᵢₐ Γᵃⱼₗ - Γᵐⱼₐ Γᵃᵢₗ)`. -/
def R (m l i j : ι) (x : V) : ℝ :=
  P.d i (P.Γ m j l) x - P.d j (P.Γ m i l) x +
    ∑ a, (P.Γ m i a x * P.Γ a j l x - P.Γ m j a x * P.Γ a i l x)

/-- The Riemann tensor `Rₖₗᵢⱼ = ∑ₘ gₖₘ Rᵐₗᵢⱼ`. The components of a tensor with `r` lower indices are
functions of the point and of the tuple `a = (a₀, …, aᵣ₋₁)` of indices. -/
def Riem (x : V) (a : Fin 4 → ι) : ℝ := ∑ m, P.g x (a 0) m * P.R m (a 1) (a 2) (a 3) x

/-- The Ricci tensor `Rₗⱼ = ∑ᵢ Rⁱₗᵢⱼ`. -/
def Ric (x : V) (a : Fin 2 → ι) : ℝ := ∑ i, P.R i (a 0) i (a 1) x

/-- The covariant derivative `∇ᵢ T_{a₁…aᵣ} = ∂ᵢ T_{a₁…aᵣ} - ∑ₛ ∑ₘ Γᵐᵢₐₛ T_{a₁…m…aᵣ}`. The new index
`i` comes first. -/
def nabla (T : V → (Fin r → ι) → ℝ) (x : V) (a : Fin (r + 1) → ι) : ℝ :=
  P.d (a 0) (fun y => T y (Fin.tail a)) x -
    ∑ s, ∑ m, P.Γ m (a 0) (a s.succ) x * T x (Function.update (Fin.tail a) s m)

/-- The iterated covariant derivative `∇ʲ T`. -/
def nablas (T : V → (Fin r → ι) → ℝ) : (j : ℕ) → V → (Fin (r + j) → ι) → ℝ
  | 0 => T
  | j + 1 => P.nabla (nablas T j)

/-- The trace `∑ᵢⱼ gⁱʲ T_{ija₁…aᵣ}` in the first two indices. -/
def tr (T : V → (Fin (r + 2) → ι) → ℝ) (x : V) (a : Fin r → ι) : ℝ :=
  ∑ i, ∑ j, (P.g x)⁻¹ i j * T x (Fin.cons i (Fin.cons j a))

end LocalMetric

/-- The squared length `|T|² = ∑ h^{a₁b₁} ⋯ h^{aᵣbᵣ} T_{a₁…aᵣ} T_{b₁…bᵣ}` for a positive definite
`h`. -/
def normSq {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (h : Matrix ι ι ℝ)
    (T : (Fin r → ι) → ℝ) : ℝ :=
  ∑ a, ∑ b, (∏ s, h⁻¹ (a s) (b s)) * T a * T b

/-! ## Riemannian three-manifolds -/

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

local notation "𝓘₃" => 𝓘(ℝ, E3)

section Riemannian

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]

variable (S) in
/-- Smooth Riemannian metrics on `S`. -/
abbrev Metric := ContMDiffRiemannianMetric 𝓘₃ ∞ E3 (fun x : S => TangentSpace 𝓘₃ x)

variable (S) in
/-- Two-tensors on `S`: a bilinear form on every tangent space. -/
abbrev Tensor2 := ∀ x : S, TangentSpace 𝓘₃ x →L[ℝ] TangentSpace 𝓘₃ x →L[ℝ] ℝ

/-- The components `h(∂ᵢ, ∂ⱼ)` of a two-tensor in a smooth chart `φ`, as functions of the
coordinates `y`. -/
def comp (φ : OpenPartialHomeomorph S E3) (h : Tensor2 S) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i j => h (φ.symm y) (mfderiv 𝓘₃ 𝓘₃ φ.symm y (EuclideanSpace.single i (1 : ℝ)))
    (mfderiv 𝓘₃ 𝓘₃ φ.symm y (EuclideanSpace.single j (1 : ℝ)))

/-- The metric `g` in the chart `φ`. -/
def inChart (φ : OpenPartialHomeomorph S E3) (g : Metric S) : LocalMetric (Fin 3) E3 where
  U := φ.target
  e i := EuclideanSpace.single i 1
  g := comp φ g.inner

section Tensors

variable (g : Metric S) (k : Tensor2 S) (x : S)

/-- The components `kᵢⱼ` in the chart at `x`, as functions of the coordinates `y`. -/
def compAt (y : E3) (a : Fin 2 → Fin 3) : ℝ := comp (chartAt E3 x) k y (a 0) (a 1)

/-- `tr k` at the point `x` -/
def trace : ℝ := (inChart (chartAt E3 x) g).tr (compAt k x) (chartAt E3 x x) ![]

/-- `div k` at the point `x`, with the components `∑ᵢⱼ gⁱʲ ∇ᵢ kⱼₗ` -/
def div : (Fin 1 → Fin 3) → ℝ :=
  let P := inChart (chartAt E3 x) g
  P.tr (P.nabla (compAt k x)) (chartAt E3 x x)

/-- the scalar curvature at the point `x` -/
def scalar : ℝ :=
  let P := inChart (chartAt E3 x) g
  P.tr P.Ric (chartAt E3 x x) ![]

/-- `|∇ʲ Ric|²` at the point `x` -/
def ricciSq (j : ℕ) : ℝ :=
  let P := inChart (chartAt E3 x) g
  normSq (P.g (chartAt E3 x x)) (P.nablas P.Ric j (chartAt E3 x x))

/-- `|∇ʲ k|²` at the point `x` -/
def tensorSq (j : ℕ) : ℝ :=
  let P := inChart (chartAt E3 x) g
  normSq (P.g (chartAt E3 x x)) (P.nablas (compAt k x) j (chartAt E3 x x))

end Tensors

/-- The Riemannian distance: the infimum of the lengths of the `C¹` paths from `x` to `y`. -/
def dist (g : Metric S) (x y : S) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : S => TangentSpace 𝓘₃ x) := ⟨g.toRiemannianMetric⟩
  riemannianEDist 𝓘₃ x y

/-- `(S, g)` is complete: every Cauchy sequence converges. -/
def Complete (g : Metric S) : Prop :=
  ∀ u : ℕ → S, (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, dist g (u i) (u j) < ε) → ∃ x, Tendsto u atTop (𝓝 x)

/-- The Riemannian volume: the measure that is `√det(gᵢⱼ) dy` in every chart of the atlas. There is
exactly one such measure on the Borel sets of a manifold with a countable atlas, and `epsilon`
selects it. -/
def vol [MeasurableSpace S] (g : Metric S) : Measure S :=
  Classical.epsilon fun μ => ∀ x, ∀ B ⊆ (chartAt E3 x).source, MeasurableSet B →
    μ B = ∫⁻ y in chartAt E3 x '' B, .ofReal √(comp (chartAt E3 x) g.inner y).det

/-- The `L²` norm on `(S, g)` of a tensor with squared length `F`. -/
def L2 [MeasurableSpace S] (g : Metric S) (F : S → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, .ofReal (F x) ∂vol g) ^ (1 / 2 : ℝ)

/-- The volume radius at scales at most one: the infimum of `vol(B(x,r)) / r³` over all `x ∈ S` and
`0 < r ≤ 1`. -/
def volumeRadius [MeasurableSpace S] (g : Metric S) : ℝ≥0∞ :=
  ⨅ (x : S) (r ∈ Ioc (0 : ℝ≥0) 1), vol g {y | dist g x y < r} / r ^ 3

/-- The square of a weighted Sobolev norm, `∑_{j ≤ m} ∫_{|y| > 1} (1 + |y|²)^{j - w} |∂ʲ f|² dy`. -/
def weightedSq (m : ℕ) (w : ℤ) (f : E3 → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m + 1), ∫⁻ y in {y | 1 < ‖y‖},
    .ofReal ((1 + ‖y‖ ^ 2) ^ (j - w) * ‖iteratedFDeriv ℝ j f y‖ ^ 2)

/-- The chart `φ` is an asymptotically flat end of `(S, g, k)`. It maps the complement of a compact
set onto `{|y| > 1}`, and in this chart
`∑_{j ≤ 2} ∫ (1 + |y|²)^{j - 1} |∂ʲ(gᵢⱼ - δᵢⱼ)|² dy` and `∑_{j ≤ 1} ∫ (1 + |y|²)^j |∂ʲkᵢⱼ|² dy` are
finite. -/
structure IsEnd (φ : OpenPartialHomeomorph S E3) (g k : Tensor2 S) : Prop where
  smooth : φ ∈ IsManifold.maximalAtlas 𝓘₃ ∞ S
  compact : IsCompact φ.sourceᶜ
  target : φ.target = {y | 1 < ‖y‖}
  metric : ∀ i j, weightedSq 2 1 (fun y => comp φ g y i j - (1 : Matrix _ _ ℝ) i j) < ⊤
  second : ∀ i j, weightedSq 1 0 (fun y => comp φ k y i j) < ⊤

/-- The slices `(S, g t, k t)`, `t ∈ J`, are asymptotically flat, continuously in time. They have
ends `φ t` which depend continuously on `t`, the points outside of the ends form a compact subset of
`J × S`, and the components of `g t` and `k t` in the charts `φ t` depend continuously on `t` in the
weighted norms of `IsEnd`. -/
def FlatFamily (J : Set ℝ) (g k : ℝ → Tensor2 S) : Prop :=
  ∃ φ : ℝ → OpenPartialHomeomorph S E3, (∀ t ∈ J, IsEnd (φ t) (g t) (k t)) ∧
    IsCompact {p : ℝ × S | p.1 ∈ J ∧ p.2 ∉ (φ p.1).source} ∧
    ContinuousOn (fun p : ℝ × S => φ p.1 p.2) {p | p.1 ∈ J ∧ p.2 ∈ (φ p.1).source} ∧
    ContinuousOn (fun p : ℝ × E3 => (φ p.1).symm p.2) (J ×ˢ {y | 1 < ‖y‖}) ∧
    ∀ t ∈ J, ∀ i j,
      Tendsto (fun s => weightedSq 2 1 fun y => comp (φ s) (g s) y i j - comp (φ t) (g t) y i j)
        (𝓝[J] t) (𝓝 0) ∧
      Tendsto (fun s => weightedSq 1 0 fun y => comp (φ s) (k s) y i j - comp (φ t) (k t) y i j)
        (𝓝[J] t) (𝓝 0)

end Riemannian

/-! ## Initial data -/

/-- Smooth maximal initial data `(S, g, k)` for the Einstein vacuum equations: a connected
three-manifold `S` with a complete Riemannian metric `g` and a symmetric two-tensor `k`, the second
fundamental form, which satisfy `tr k = 0` and the constraint equations `R = |k|²` and `div k = 0`.
-/
structure InitialData where
  S : Type*
  [topology : TopologicalSpace S] [hausdorff : T2Space S] [countable : SecondCountableTopology S]
  [connected : ConnectedSpace S] [charts : ChartedSpace E3 S] [manifold : IsManifold 𝓘₃ ∞ S]
  g : Metric S
  k : Tensor2 S
  smooth : ∀ x i j, ContDiffOn ℝ ∞ (fun y => comp (chartAt E3 x) k y i j) (chartAt E3 x).target
  symmetric : ∀ x v w, k x v w = k x w v
  complete : Complete g
  maximal : ∀ x, trace g k x = 0
  hamiltonian : ∀ x, scalar g x = tensorSq g k x 0
  momentum : ∀ x, div g k x = 0

namespace InitialData

attribute [instance] topology hausdorff countable connected charts manifold

variable (D : InitialData)

instance : MeasurableSpace D.S := borel D.S

/-- `(S, g, k)` is asymptotically flat with one end. -/
def AsymptoticallyFlat : Prop := ∃ φ, IsEnd φ D.g.inner D.k

/-- The size `∑_{j ≤ m} (‖∇ʲ Ric‖ + ‖∇ʲ⁺¹ k‖)` in `L²(S, g)`. For `m = 0` it is `‖Ric‖ + ‖∇k‖`. -/
def size (m : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (m + 1),
    (L2 D.g (ricciSq D.g · j) + L2 D.g (tensorSq D.g D.k · (j + 1)))

end InitialData

/-! ## Developments -/

section Spacetime

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
  (n : ℝ → S → ℝ) (g : ℝ → Metric S)

/-- The spacetime metric `𝐠 = -n² dt² + g t` on `[0,T] × S` in the coordinates `(t, y)` given by a
chart `φ` of `S`. The index `Sum.inl 0` stands for `t`, the indices `Sum.inr i` stand for `yᵢ`. -/
def spacetimeMetric (T : ℝ) (φ : OpenPartialHomeomorph S E3) :
    LocalMetric (Fin 1 ⊕ Fin 3) (ℝ × E3) where
  U := Icc 0 T ×ˢ φ.target
  e := Sum.elim (fun _ => (1, 0)) fun i => (0, EuclideanSpace.single i 1)
  g z := .fromBlocks (.of fun _ _ => -n z.1 (φ.symm z.2) ^ 2) 0 0 (comp φ (g z.1).inner z.2)

/-- For a positive lapse `n`, the curve `t ↦ (t, x t)` on the open interval `I` is causal: it is
continuous and piecewise `C¹`, with `|dx/dt| ≤ n`. -/
def CausalOn (x : ℝ → S) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (∃ ε > 0, ContMDiffOn 𝓘(ℝ) 𝓘₃ 1 x (Icc (t - ε) t) ∧
      ContMDiffOn 𝓘(ℝ) 𝓘₃ 1 x (Icc t (t + ε))) ∧
    (MDifferentiableAt 𝓘(ℝ) 𝓘₃ x t →
      (g t).inner (x t) (mfderiv 𝓘(ℝ) 𝓘₃ x t (1 : ℝ)) (mfderiv 𝓘(ℝ) 𝓘₃ x t (1 : ℝ)) ≤ n t (x t) ^ 2)

end Spacetime

/-- A development of the initial data `D` on the time interval `[0,T]`: a smooth solution
`𝐠 = -n² dt² + g t` of the Einstein vacuum equations on `[0,T] × S`. The slices `{t} × S` are
complete, asymptotically flat, maximal Cauchy hypersurfaces, and `n → 1` at infinity. Only the
values of `n`, `g` and `k` at times in `[0,T]` matter. -/
structure Development (D : InitialData) (T : ℝ) where
  /-- the lapse -/
  n : ℝ → D.S → ℝ
  /-- the induced metric of `{t} × S` -/
  g : ℝ → Metric D.S
  /-- the second fundamental form of `{t} × S` -/
  k : ℝ → Tensor2 D.S
  pos : 0 < T
  smooth_n : ∀ x, ContDiffOn ℝ ∞ (fun z : ℝ × E3 => n z.1 ((chartAt E3 x).symm z.2))
    (Icc 0 T ×ˢ (chartAt E3 x).target)
  smooth_g : ∀ x i j, ContDiffOn ℝ ∞ (fun z : ℝ × E3 => comp (chartAt E3 x) (g z.1).inner z.2 i j)
    (Icc 0 T ×ˢ (chartAt E3 x).target)
  positive : ∀ t ∈ Icc 0 T, ∀ x, 0 < n t x
  /-- `∂ₜ g = -2 n k` -/
  second_form : ∀ t ∈ Icc 0 T, ∀ x v w,
    HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * n t x * k t x v w) (Icc 0 T) t
  /-- `Ric(𝐠) = 0` -/
  vacuum : ∀ t ∈ Icc 0 T, ∀ x a,
    (spacetimeMetric n g T (chartAt E3 x)).Ric (t, chartAt E3 x x) a = 0
  /-- `tr k = 0` -/
  maximal : ∀ t ∈ Icc 0 T, ∀ x, trace (g t) (k t) x = 0
  initial : g 0 = D.g ∧ k 0 = D.k
  complete : ∀ t ∈ Icc 0 T, Complete (g t)
  /-- The slices are Cauchy hypersurfaces: every causal curve on a time interval `(a,b)` has limits
  at both ends, so it can only end at the times `0` and `T`. -/
  cauchy : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x, CausalOn n g x (Ioo a b) →
    (∃ p, Tendsto x (𝓝[>] a) (𝓝 p)) ∧ ∃ p, Tendsto x (𝓝[<] b) (𝓝 p)
  lapse : ∀ t ∈ Icc 0 T, Tendsto (n t) (cocompact D.S) (𝓝 1)
  /-- The slices are asymptotically flat, continuously in time near every time. -/
  flat : ∀ t ∈ Icc 0 T, ∃ ε > 0,
    FlatFamily (Icc 0 T ∩ Icc (t - ε) (t + ε)) (fun s => (g s).inner) k

namespace Development

variable {D : InitialData} {T : ℝ} (E : Development D T)

/-- `‖𝐃ʲ𝐑‖` in `L²` of the slice `{t} × S`, where `𝐑` is the Riemann tensor of the spacetime.
Lengths of spacetime tensors are taken in the positive definite metric `n² dt² + g t`. -/
def curvature (j : ℕ) (t : ℝ) : ℝ≥0∞ :=
  L2 (E.g t) fun x =>
    let P := spacetimeMetric E.n E.g T (chartAt E3 x)
    let y := chartAt E3 x x
    normSq (.fromBlocks (.of fun _ _ => E.n t x ^ 2) 0 0 (comp (chartAt E3 x) (E.g t).inner y))
      (P.nablas P.Riem j (t, y))

/-- `‖∇ʲk‖` in `L²` of the slice `{t} × S`. -/
def secondForm (j : ℕ) (t : ℝ) : ℝ≥0∞ := L2 (E.g t) (tensorSq (E.g t) (E.k t) · j)

end Development

/-! ## Comparison with the library

The library has the same definitions in the namespace `Curvature.Showcase`. Definitions with the
same text are equal by computation. The structures and the iterated derivative are compared here. -/

section Comparison

open Curvature

/-- a local metric as an object of the library -/
def LocalMetric.lib {ι V : Type*} (P : LocalMetric ι V) : Showcase.LocalMetric ι V :=
  ⟨P.U, P.e, P.g⟩

theorem LocalMetric.nablas_lib {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r : ℕ} (P : LocalMetric ι V) (T : V → (Fin r → ι) → ℝ) (j : ℕ) :
    P.nablas T j = P.lib.nablas T j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg P.nabla ih

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]

theorem ricciSq_lib (g : Metric S) (x : S) (j : ℕ) : ricciSq g x j = Showcase.ricciSq g x j :=
  congrArg (fun F : E3 → (Fin (2 + j) → Fin 3) → ℝ =>
    normSq ((inChart (chartAt E3 x) g).g (chartAt E3 x x)) (F (chartAt E3 x x)))
    (LocalMetric.nablas_lib _ _ j)

theorem tensorSq_lib (g : Metric S) (k : Tensor2 S) (x : S) (j : ℕ) :
    tensorSq g k x j = Showcase.tensorSq g k x j :=
  congrArg (fun F : E3 → (Fin (2 + j) → Fin 3) → ℝ =>
    normSq ((inChart (chartAt E3 x) g).g (chartAt E3 x x)) (F (chartAt E3 x x)))
    (LocalMetric.nablas_lib _ _ j)

omit [IsManifold 𝓘₃ ∞ S] in
theorem isEnd_lib {φ : OpenPartialHomeomorph S E3} {g k : Tensor2 S} :
    IsEnd φ g k ↔ Showcase.IsEnd φ g k :=
  ⟨fun h => ⟨h.smooth, h.compact, h.target, h.metric, h.second⟩,
    fun h => ⟨h.smooth, h.compact, h.target, h.metric, h.second⟩⟩

omit [IsManifold 𝓘₃ ∞ S] in
theorem flatFamily_lib {J : Set ℝ} {g k : ℝ → Tensor2 S} :
    FlatFamily J g k ↔ Showcase.FlatFamily J g k :=
  exists_congr fun _ => and_congr_left' (forall₂_congr fun _ _ => isEnd_lib)

end

/-- initial data as an object of the library -/
def InitialData.lib (D : InitialData) : Showcase.InitialData where
  S := D.S
  g := D.g
  k := D.k
  smooth := D.smooth
  symmetric := D.symmetric
  complete := D.complete
  maximal := D.maximal
  hamiltonian x := (D.hamiltonian x).trans (tensorSq_lib _ _ _ _)
  momentum := D.momentum

theorem InitialData.size_lib (D : InitialData) (m : ℕ) : D.size m = D.lib.size m := by
  refine Finset.sum_congr rfl fun j _ => congrArg₂ _ (congrArg (L2 D.g) ?_) (congrArg (L2 D.g) ?_)
  · exact funext fun x => ricciSq_lib _ _ _
  · exact funext fun x => tensorSq_lib _ _ _ _

theorem InitialData.flat_lib (D : InitialData) (h : D.AsymptoticallyFlat) :
    D.lib.AsymptoticallyFlat :=
  h.imp fun _ => isEnd_lib.mp

variable {D : InitialData} {T : ℝ}

/-- a development as an object of the library -/
def Development.lib (E : Development D T) : Showcase.Development D.lib T where
  n := E.n
  g := E.g
  k := E.k
  pos := E.pos
  smooth_n := E.smooth_n
  smooth_g := E.smooth_g
  positive := E.positive
  second_form := E.second_form
  vacuum := E.vacuum
  maximal := E.maximal
  initial := E.initial
  complete := E.complete
  cauchy := E.cauchy
  lapse := E.lapse
  flat t ht := (E.flat t ht).imp fun _ h => ⟨h.1, flatFamily_lib.mp h.2⟩

/-- a development of the library as a development -/
def Development.ofLib (E : Showcase.Development D.lib T) : Development D T where
  n := E.n
  g := E.g
  k := E.k
  pos := E.pos
  smooth_n := E.smooth_n
  smooth_g := E.smooth_g
  positive := E.positive
  second_form := E.second_form
  vacuum := E.vacuum
  maximal := E.maximal
  initial := E.initial
  complete := E.complete
  cauchy := E.cauchy
  lapse := E.lapse
  flat t ht := (E.flat t ht).imp fun _ h => ⟨h.1, flatFamily_lib.mpr h.2⟩

theorem Development.curvature_lib (E : Development D T) (j : ℕ) (t : ℝ) :
    E.curvature j t = E.lib.curvature j t :=
  congrArg (L2 (E.g t)) <| funext fun x =>
    congrArg (fun F : ℝ × E3 → (Fin (4 + j) → Fin 1 ⊕ Fin 3) → ℝ => normSq
      (.fromBlocks (.of fun _ _ => E.n t x ^ 2) 0 0
        (comp (chartAt E3 x) (E.g t).inner (chartAt E3 x x))) (F (t, chartAt E3 x x)))
      (LocalMetric.nablas_lib _ _ j)

theorem Development.secondForm_lib (E : Development D T) (j : ℕ) (t : ℝ) :
    E.secondForm j t = E.lib.secondForm j t :=
  congrArg (L2 (E.g t)) <| funext fun _ => tensorSq_lib _ _ _ _

end Comparison

/-! ## The theorems -/

/-- **The bounded `L²` curvature theorem.** For all `M` and `ν > 0` there are a time `T > 0` and
constants `C` and `A m` with the following property. Let `D` be smooth, asymptotically flat, maximal
vacuum initial data with `‖Ric‖ + ‖∇k‖ ≤ M` in `L²` and volume radius at least `ν`. Assume that the
`L²` norms of all derivatives of `Ric` and `∇k` are finite. `T`, `C` and `A m` do not depend on the
size of these norms.

* There is a development of `D` on the time interval `[0,T]`.
* On every slice `‖𝐑‖ + ‖∇k‖ ≤ C` in `L²`, and the volume radius is at least `1/C`.
* All higher derivatives are controlled: for every `m ≥ 1`,
  `∑_{j ≤ m} ‖𝐃ʲ𝐑‖ ≤ A m · ∑_{j ≤ m} (‖∇ʲ Ric‖ + ‖∇ʲ⁺¹ k‖)`.
* The slices are asymptotically flat, continuously in time on all of `[0,T]`.
* The development is unique: every other one has the same `n` and `g` at all common times. -/
theorem bounded_L2_curvature (M ν : ℝ≥0) (hν : 0 < ν) :
    ∃ (T : ℝ) (C : ℝ≥0) (A : ℕ → ℝ≥0), 0 < T ∧ 0 < C ∧ ∀ D : InitialData,
      D.AsymptoticallyFlat → (∀ m, D.size m < ⊤) → D.size 0 ≤ M → ν ≤ volumeRadius D.g →
      ∃ E : Development D T,
        (∀ t ∈ Icc 0 T, E.curvature 0 t + E.secondForm 1 t ≤ C ∧ 1 / C ≤ volumeRadius (E.g t)) ∧
        (∀ m ≥ 1, ∀ t ∈ Icc 0 T,
          ∑ j ∈ Finset.range (m + 1), E.curvature j t ≤ A m * D.size m) ∧
        FlatFamily (Icc 0 T) (fun t => (E.g t).inner) E.k ∧
        ∀ T' : ℝ, ∀ E' : Development D T', ∀ t ∈ Icc 0 (min T T'),
          E'.n t = E.n t ∧ E'.g t = E.g t := by
  obtain ⟨T, C, A, hT, hC, h⟩ := Curvature.Showcase.bounded_curvature M ν hν
  refine ⟨T, C, A, hT, hC, fun D hD hm hM hv => ?_⟩
  obtain ⟨E, h₁, h₂, h₃, h₄⟩ :=
    h D.lib (D.flat_lib hD) (fun m => D.size_lib m ▸ hm m) (D.size_lib 0 ▸ hM) hv
  let F : Development D T := .ofLib E
  refine ⟨F, fun t ht => ?_, fun m hm t ht => ?_, flatFamily_lib.mpr h₃,
    fun T' E' t ht => h₄ T' E'.lib t ht⟩
  · rw [F.curvature_lib, F.secondForm_lib]
    exact h₁ t ht
  · simp only [F.curvature_lib, D.size_lib]
    exact h₂ m hm t ht

/-- **The estimates on a given development.** The same bounds hold on every given development of
`D`, at all times `t ≤ T` at which it exists. The estimate of order `m` only needs that the initial
norms up to order `m` are finite. -/
theorem bounds_on_given_development (M ν : ℝ≥0) (hν : 0 < ν) :
    ∃ (T : ℝ) (C : ℝ≥0) (A : ℕ → ℝ≥0), 0 < T ∧ 0 < C ∧ ∀ D : InitialData,
      D.AsymptoticallyFlat → D.size 0 ≤ M → ν ≤ volumeRadius D.g →
      ∀ T' : ℝ, ∀ E : Development D T', ∀ t ∈ Icc 0 (min T T'),
        E.curvature 0 t + E.secondForm 1 t ≤ C ∧ 1 / C ≤ volumeRadius (E.g t) ∧
        ∀ m ≥ 1, D.size m < ⊤ →
          ∑ j ∈ Finset.range (m + 1), E.curvature j t ≤ A m * D.size m := by
  obtain ⟨T, C, A, hT, hC, h⟩ := Curvature.Showcase.given_development M ν hν
  refine ⟨T, C, A, hT, hC, fun D hD hM hv T' E t ht => ?_⟩
  simp only [E.curvature_lib, E.secondForm_lib, D.size_lib]
  exact h D.lib (D.flat_lib hD) (D.size_lib 0 ▸ hM) hv T' E.lib t ht

end BoundedL2Curvature
