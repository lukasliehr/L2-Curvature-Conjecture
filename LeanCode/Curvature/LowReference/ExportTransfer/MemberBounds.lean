import Curvature.Cartan.Remainder.Window
import Curvature.LowReference.ExportTransfer.Statement
import Curvature.LowReference.LowBounds
import Curvature.Recovery.Budgets.LeafScalar

/-!
# The Cartan remainder of the normalized member

For `st:fd180-7:cartan`. The labels are a global chart of every leaf of the normalized member. In
this chart the leaf metric is that of the selected product. So it has the comparison two, and the
coefficient paths of the selected product at the order zero give `D_x g ∈ L²(dx)` on every leaf,
also at the caps. The low estimates with the constant `U₀` contain (LB1) and (LB2) with `3U₀`, and
the theorem `st:a20-cartan-remainder:window` applies leaf by leaf. The norms of the metric
derivatives do not enter the constant.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.LowReference

open Cartan (Potential)
open Cartan.Remainder (FlatChart Splits framed_slices framed_weak remainderArray source_splits
  weakFactor weakFactor_nonneg weakSlice)
open Connection (Setting)
open Harmonic (X)
open Recovery
open Sobolev (axis classicalGradient)
open Terminal (components)

local notation "S₃" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-! ### The metric derivatives in the labels -/

/-- The coefficient bounds contain the square integrability of the first derivatives of every entry
of the metric, at every time of the closed interval. -/
theorem CoefficientBounds.entry_gradient {a b l ν : ℝ} {g : ℝ → BilinearField S₃ X}
    {n : ℝ → X → ℝ} {k : ℝ → BilinearField S₃ X} (H : CoefficientBounds a b l ν g n k) {t : ℝ}
    (ht : t ∈ Icc a b) (i j c : Fin 3) :
    MemLp (fun y => fderiv ℝ (fun z : X => g t z (b₃ i) (b₃ j)) y (b₃ c)) 2 volume := by
  obtain ⟨F,-,hF⟩ := H.metric_path 0
  obtain ⟨G,-,hG⟩ := H.bounded_metric 1
  have h₁ : MemLp (classicalGradient (components (g t))) 2 volume :=
    (memLp_congr_ae (hF t ht)).mp (Lp.memLp _)
  have h₀ : Connection.Buffer.Cb.field (G t) = components (g t) := hG t ht
  have hd : Differentiable ℝ (components (g t)) :=
    h₀ ▸ (Connection.Buffer.Cb.regular (G t)).differentiable (by simp)
  let e : Coulomb.Mat₃ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have h₂ : MemLp (fun y => e (classicalGradient (components (g t)) y c)) 2 volume :=
    e.comp_memLp' (memLp_piLp_iff.mp h₁ c)
  refine h₂.ae_eq (.of_forall fun y => ?_)
  have h₃ : HasFDerivAt (fun z => e (components (g t) z))
      (e.comp (fderiv ℝ (components (g t)) y)) y := e.hasFDerivAt.comp y (hd y).hasFDerivAt
  have h₄ : (fun z : X => g t z (b₃ i) (b₃ j)) = fun z => e (components (g t) z) := by
    funext z
    rw [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply]
    rfl
  change e (fderiv ℝ (components (g t)) y (axis c)) =
    fderiv ℝ (fun z : X => g t z (b₃ i) (b₃ j)) y (b₃ c)
  rw [h₄,h₃.fderiv,EuclideanSpace.basisFun_apply]
  rfl

end Curvature.LowReference

namespace Curvature.LowReference.ExportTransfer

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Cartan (Potential)
open Cartan.Remainder (FlatChart Splits framed_slices framed_weak remainderArray source_splits
  weakFactor weakFactor_nonneg weakSlice)
open Connection (Setting)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected
open Recovery
open Terminal (InputChoices PreparedInput)

local notation "S₃" => 𝓘(ℝ,X)

universe u v₁ v₂ v₃

section Member

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {Q : InputChoices p} {N : BufferNumbers} {D : PreparedInput Q} {R : SelectedProduct.{u} N D 1}
  {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
  {C₀ : Setting I₀ g₀ t₀} {P : FramedProduct C₀ 0 1 2} {B₀ : Potential I₀ M₀}

/-- The leaves of the member have the metric of the selected product in the labels. -/
theorem Member.leaf_metric (h : Member R P B₀) (s : P.J) :
    inducedField S₃ I₀ (P.leaf s) g₀ = R.product.leafMetric s.val := by
  have h₁ : P.leaf s = NormalLapse.leaf P.point s.val := funext fun x => (P.point_leaf s x).symm
  funext x
  have h₂ : (AtomData.labels P).g (s.val,x) = R.product.g (s.val,x) :=
    h.product.g ⟨s.property,mem_univ _⟩
  rw [h₁]
  exact h₂

/-- The labels are a global chart of the leaves of the member with the comparison two and square
integrable metric derivatives. -/
theorem Member.flat (h : Member R P B₀) (s : P.J) :
    FlatChart (inducedField S₃ I₀ (P.leaf s) g₀) := by
  refine ⟨Optical.Lapse.cartesian,?_,fun i j k => ?_⟩
  · rw [Optical.Lapse.cartesian_metric,(P.coordinates (P.leaf s 0)).2.2 s]
    exact fun x v => P.comparable s.val s.property x v
  · obtain ⟨Λ,ν,H⟩ := R.coefficients
    have hm : inducedField S₃ I₀ (P.leaf s) g₀ =
        chartMetric R.development (Diffeomorph.refl S₃ X ∞) s.val :=
      (h.leaf_metric s).trans (induced_refl _).symm
    rw [Optical.Lapse.cartesian_metric,hm]
    exact H.toCoefficientBounds.entry_gradient s.property i j k

end Member

/-! ### The weak norm of the remainder -/

/-- The potential equation at every point of a framed product. -/
theorem member_equation {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀] {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ}
    {C₀ : Setting I₀ g₀ t₀} {S : ℝ} {P : FramedProduct C₀ 0 S 2} {B₀ : Potential I₀ M₀}
    (h : P.slab.Normalized B₀) (l : Fin 3) (u v : Fin 4) (p : M₀) :
    C₀.lap (fun q => B₀.B l q u v) p = -Recovery.curlA C₀ l p u v := by
  let s : P.J := ⟨(P.chart.map p).1,(P.chart.mem p).1⟩
  have hp : -C₀.lap (fun q => B₀.B l q u v) (P.leaf s (P.chart.map p).2) =
      Recovery.curlA C₀ l (P.leaf s (P.chart.map p).2) u v :=
    (FramedSlab.normalized_iff.mp h l u v s).2.2 (P.chart.map p).2
  have he : P.leaf s (P.chart.map p).2 = p := (P.point_leaf s _).symm.trans (P.point_map p)
  rw [he] at hp
  exact neg_eq_iff_eq_neg.mp hp

/-- **The Cartan bound on the normalized member.** The weak norm of the remainder Z is quadratically
small on every leaf. The constant is chosen after the constant `U₀` of the low estimates. -/
theorem member_weak (U₀ : ℝ) (hU : 1 ≤ U₀) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {E₀ : Type v₁} {H₀ : Type v₂} {M₀ : Type v₃} [NormedAddCommGroup E₀]
      [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] [TopologicalSpace M₀]
      [ChartedSpace H₀ M₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [IsManifold I₀ ∞ M₀]
      {g₀ : BilinearField I₀ M₀} {t₀ : M₀ → ℝ} {C₀ : Setting I₀ g₀ t₀} {S : ℝ}
      (P : FramedProduct C₀ 0 S 2) (B₀ : Potential I₀ M₀) (Φ₀ : FaceFamily I₀ g₀ t₀) {m : ℝ},
      (∀ s, FlatChart (inducedField S₃ I₀ (P.leaf s) g₀)) → LowEstimates P B₀ Φ₀ U₀ m →
        ∀ s, weakSlice P.slab.leaves (remainderArray B₀ C₀) s ≤ ENNReal.ofReal (c * m ^ 2) := by
  obtain ⟨c₀,hc₀,hS⟩ := source_splits.{v₁,v₂,v₃}
  have hU₀ : 0 ≤ U₀ := zero_le_one.trans hU
  have hK : 0 ≤ 3 * U₀ := by positivity
  have hw := weakFactor_nonneg hK hc₀
  have hc : 0 ≤ 16 * (weakFactor (3 * U₀) c₀ + 3 * U₀ + U₀ + (3 * U₀) ^ 2) := by positivity
  refine ⟨_,hc,?_⟩
  intro E₀ H₀ M₀ _ _ _ _ _ _ I₀ _ g₀ t₀ C₀ S P B₀ Φ₀ m hf h s
  have F := h.leafBounds
  have hs := hS C₀ P.slab.vacuum P.slab.coulomb B₀.smooth (member_equation h.normalized)
  have hW := framed_weak hK h.positive.le h.small hc₀ hs F
    (fun s => (Budgets.leafEstimates_mono (by linarith only [hU₀] : U₀ ≤ 3 * U₀)
      (h.leaf s)).bounds) hf s
  have hE : P.slab.leaves.slice 3 (grad C₀ (curlError C₀ B₀.B)) s ≤
      ENNReal.ofReal (3 * U₀ * m ^ 2) :=
    (P.slab.leaves.slice_le_meet (by simp) s).trans (F.error s)
  have hT : P.slab.leaves.slice 3 (grad C₀ (temporalField C₀)) s ≤ ENNReal.ofReal (U₀ * m ^ 2) :=
    (P.slab.leaves.slice_le_meet (ps := [2,3]) (by simp) s).trans
      ((le_add_self.trans le_self_add).trans (h.product.temporal s))
  have hA : P.slab.leaves.slice 6 (connectionField C₀) s ^ 2 ≤
      ENNReal.ofReal ((3 * U₀) ^ 2 * m ^ 2) := by
    refine (pow_le_pow_left' ((P.slab.leaves.slice_le_meet (ps := [4,6]) (by simp) s).trans
      ((le_add_self.trans (le_self_add.trans le_self_add)).trans (F.connection s))) 2).trans_eq ?_
    rw [← ENNReal.ofReal_pow (mul_nonneg hK h.positive.le),mul_pow]
  have hm := sq_nonneg m
  refine (framed_slices P.slab B₀ s).2.trans ((mul_le_mul_right (add_le_add (add_le_add
    (add_le_add hW hE) hT) hA) _).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_ofNat 16,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end Curvature.LowReference.ExportTransfer
