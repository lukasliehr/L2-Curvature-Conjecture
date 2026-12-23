import Curvature.Geometry.NormalLapse.Patch
import Curvature.Geometry.Intrinsic
import Curvature.Geometry.NormalLapse.Differential

/-!
# The ambient geometry of a smooth product in the coordinates of a patch

On a patch of a smooth normal product the pullback of the ambient metric is the form field
`B = -n² ds² + h`, extended to an open set. The differential of the product in the coordinates is an
isomorphism onto the ambient tangent space, also at the time faces. It carries the metric, the
curvature jets and the Ricci tensor of `B` to those of the ambient metric, and `n² ds² + h` to the
positive form of the unit normal.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.NormalLapse.Patch
open NormalFoliation (space time)
open Chart

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace V N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {X : ℝ × N → M} {χ : OpenPartialHomeomorph N V}
    [IsManifold I ∞ M]
    {s : ℝ} {x : N} (C : Patch I g J t X χ)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- The pushforward of coordinate vectors by the product. -/
def push (s : ℝ) (x : N) : (ℝ × V) →L[ℝ] TangentSpace I (X (s,x)) :=
  (chartD I C.a (X (s,x))).inverse.comp (fderiv ℝ C.R.f (s,χ x))

variable (hs : s ∈ J.carrier) (hx : x ∈ χ.source) (hW : (s,χ x) ∈ C.W)
include hs hx hW

omit [IsManifold I ∞ M] in
theorem mem_side : (s,χ x) ∈ (J.carrier ×ˢ χ.target) ∩ C.W :=
  ⟨⟨hs,χ.map_source hx⟩,hW⟩

theorem chartD_push (v : ℝ × V) :
    chartD I C.a (X (s,x)) (C.push s x v) = fderiv ℝ C.R.f (s,χ x) v :=
  (chartD_invertible I (C.metric s hs x hx hW).source).self_apply_inverse _

theorem push_invertible : (C.push s x).IsInvertible :=
  (chartD_invertible I (C.metric s hs x hx hW).source).inverse.comp
    (C.pull.invertible (C.mem_side hs hx hW))

omit [IsManifold I ∞ M] in
theorem representative_eq : C.R.f (s,χ x) = extChartAt I C.a (X (s,x)) :=
  C.R.agrees s hs x hx (C.sub hW)

/-- The form field of the patch is the pullback of the ambient metric. -/
theorem metric_push (u v : ℝ × V) :
    g (X (s,x)) (C.push s x u) (C.push s x v) = C.B (s,χ x) u v := by
  have hA := C.metric s hs x hx hW
  rw [← hA.eval hA.source hA.mem, C.chartD_push hs hx hW, C.chartD_push hs hx hW,
    ← C.representative_eq hs hx hW, C.pull.metric _ (C.mem_side hs hx hW)]

/-- The ambient curvature jets in the coordinates of the patch. -/
theorem jet_push (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M)) (j : ℕ)
    (v : Fin (4 + j) → ℝ × V) :
    hg.jet j (X (s,x)) (fun i => C.push s x (v i)) = curvatureJet C.B j (s,χ x) v := by
  rw [hg.jet_eq ha (C.metric s hs x hx hW), C.pull.curvatureJet_map j (C.mem_side hs hx hW),
    C.representative_eq hs hx hW]
  change curvatureJet C.A j (extChartAt I C.a (X (s,x)))
    (fun i => chartD I C.a (X (s,x)) (C.push s x (v i))) = _
  simp only [C.chartD_push hs hx hW]

/-- The ambient Ricci tensor in the coordinates of the patch. -/
theorem ricci_push (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    (v : Fin 2 → ℝ × V) :
    hg.ricciJet 0 (X (s,x)) (fun i => C.push s x (v i)) = ricci C.B (s,χ x) (v 0) (v 1) := by
  rw [hg.ricciJet_eq ha (C.metric s hs x hx hW), C.pull.ricci_map (C.mem_side hs hx hW),
    C.representative_eq hs hx hW]
  change ricci C.A (extChartAt I C.a (X (s,x))) (chartD I C.a (X (s,x)) (C.push s x (v 0)))
    (chartD I C.a (X (s,x)) (C.push s x (v 1))) = _
  simp only [C.chartD_push hs hx hW]

/-- The ambient Ricci tensor vanishes at a point if and only if its components in the coordinates
vanish. -/
theorem ricci_eq_zero_iff (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    {ι : Type*} (b : Basis ι ℝ (ℝ × V)) :
    hg.ricciJet 0 (X (s,x)) = 0 ↔ ∀ i j, ricci C.B (s,χ x) (b i) (b j) = 0 := by
  constructor
  · intro H i j
    have h := C.ricci_push hs hx hW hg ha ![b i, b j]
    rw [H] at h
    exact h.symm
  · intro H
    have h₀ : ricci C.B (s,χ x) = 0 := by
      refine ContinuousLinearMap.coe_injective (b.ext fun i => ?_)
      exact ContinuousLinearMap.coe_injective (b.ext fun j => H i j)
    ext v
    choose w hw using fun i => (C.push_invertible hs hx hW).surjective (v i)
    obtain rfl : (fun i => C.push s x (w i)) = v := funext hw
    rw [C.ricci_push hs hx hW hg ha, h₀]
    rfl

variable (P : Product (V := V) I g J t X)
include P

/-- The time direction of the coordinates is carried to the normal velocity. -/
theorem push_time : C.push s x (time V) = normalVelocity I g t (X (s,x)) := by
  apply (chartD_invertible I (C.metric s hs x hx hW).source).injective
  rw [C.chartD_push hs hx hW, C.R.time_deriv P hs hx (C.sub hW)]

/-- The positive form of the unit normal is `n² ds² + h` in the coordinates of the patch. -/
theorem form_push (u v : ℝ × V) :
    Observer.form (g (X (s,x))).toBilinForm (normal I g t (X (s,x)))
      (C.push s x u) (C.push s x v) =
      C.n (s,χ x) ^ 2 * u.1 * v.1 + C.h (s,χ x) u.2 v.2 := by
  let p := X (s,x)
  have hn : 0 < C.n (s,χ x) := C.block.positive _ hW
  have hl : Curvature.lapse I g t p = C.n (s,χ x) := (C.lapse s hs x hx hW).symm
  have hT (w : ℝ × V) : g p (C.push s x w) (normal I g t p) = -(C.n (s,χ x) * w.1) := by
    have h₁ := C.metric_push hs hx hW w (time V)
    rw [C.push_time hs hx hW P, C.block.block _ hW, normalVelocity, map_smul, smul_eq_mul] at h₁
    change Curvature.lapse I g t p * g p (C.push s x w) (normal I g t p) =
      -(C.n (s,χ x)) ^ 2 * w.1 * 1 + C.h (s,χ x) w.2 0 at h₁
    rw [hl, map_zero] at h₁
    apply mul_left_cancel₀ hn.ne'
    rw [h₁]
    ring
  rw [Observer.form_apply]
  change g p (C.push s x u) (C.push s x v) + 2 * g p (C.push s x u) (normal I g t p) *
    g p (C.push s x v) (normal I g t p) = _
  rw [hT, hT, C.metric_push hs hx hW, C.block.block _ hW]
  ring

end Curvature.NormalLapse.Patch
