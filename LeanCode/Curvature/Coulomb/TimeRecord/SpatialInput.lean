import Curvature.Strategy.Framed.Basic
import Curvature.Terminal.WindowBounds.Classes

/-!
# The spatial connection and the curvature of a framed window

For `st:fd198-1:spatial-record`. Let `g,g⁻¹,n,n⁻¹,E` be smooth paths into the bounded spaces and
`D_xg,D_xn,D_xE,k` smooth paths into the Sobolev spaces. With `e_i = E_i^p∂_p` the entries
`(A_i)_{lj} = g_{hq}E_l^h(E_i^p∂_pE_j^q + Γ^q_{pd}E_i^pE_j^d)`, `(A_i)_{0j} = k_{pq}E_i^pE_j^q` and
`a_i = n⁻¹E_i^p∂_pn` have one Sobolev factor in every product, and all other factors are bounded.
The curvature entries of the frame are contractions of the components in the basis `(T,∂₁,∂₂,∂₃)`
with bounded factors.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Matrix Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint)
open Connection (lower sign)
open Coulomb.Window (BoundedPath SobolevPath product)
open Harmonic (X)
open LowReference
open LowReference.JetData (matrixEntry)
open Optical.Lapse (Framed slab)
open Sobolev (axis classicalGradient)
open Strategy.NormalGraph (curvatureArray metricArray mixedBasis secondArray)

/-- The hypotheses of `st:fd198-1:spatial-record` on `[0,a] × ℝ³`, with all norms for `dx`. The
order `⊤` in time stands for all finite orders. The frame is `e_i = E_i^p∂_p`. -/
structure SpatialInput {a : ℝ} (B : Framed a) (Λ ν : ℝ) : Prop where
  one_le : 1 ≤ Λ
  pos : 0 < ν
  comparison : ∀ z ∈ slab a, ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ B.g z v v ∧ B.g z v v ≤ Λ * ‖v‖ ^ 2
  lapse : ∀ z ∈ slab a, B.n z ∈ Icc ν 1
  metric : ∀ m, BoundedPath 0 a ⊤ m (metricArray B)
  inverse : ∀ m, BoundedPath 0 a ⊤ m fun t x => (metricArray B t x)⁻¹
  lapse_path : ∀ m, BoundedPath 0 a ⊤ m fun t x => B.n (t,x)
  reciprocal : ∀ m, BoundedPath 0 a ⊤ m fun t x => (B.n (t,x))⁻¹
  metric_gradient : ∀ m, SobolevPath 0 a ⊤ m fun t => classicalGradient (metricArray B t)
  lapse_gradient : ∀ m, SobolevPath 0 a ⊤ m fun t => classicalGradient fun x : X => B.n (t,x)
  second : ∀ m, SobolevPath 0 a ⊤ m (secondArray B)
  frame : ∀ m, BoundedPath 0 a ⊤ m (LowReference.frameArray B)
  frame_gradient : ∀ m, SobolevPath 0 a ⊤ m fun t => classicalGradient (LowReference.frameArray B t)

namespace SpatialInput

variable {a Λ ν : ℝ} {B : Framed a} (h : SpatialInput B Λ ν)
include h

/-! ### The coefficients -/

theorem metric_class : ClassB 0 a fun z => metricArray B z.1 z.2 where
  bounded := ⟨smooth_metric B, h.metric⟩
  gradient := ⟨smooth_gradient B.length (smooth_metric B), h.metric_gradient⟩

theorem frame_class : ClassB 0 a fun z => LowReference.frameArray B z.1 z.2 where
  bounded := ⟨smooth_frame B, h.frame⟩
  gradient := ⟨smooth_gradient B.length (smooth_frame B), h.frame_gradient⟩

theorem second_class : ClassH 0 a fun z => secondArray B z.1 z.2 := ⟨smooth_second B, h.second⟩

theorem lapse_class : ClassB 0 a B.n where
  bounded := ⟨B.smooth_n, h.lapse_path⟩
  gradient := ⟨smooth_gradient B.length B.smooth_n, h.lapse_gradient⟩

theorem reciprocal_class : ClassC 0 a fun z => (B.n z)⁻¹ := ClassC.of_paths B.length h.reciprocal

theorem metric_entry (p q : Fin 3) : ClassB 0 a fun z => metricArray B z.1 z.2 p q :=
  h.metric_class.linear (matrixEntry p q)

theorem frame_entry (p i : Fin 3) : ClassB 0 a fun z => (B.e i.succ z).2 p :=
  h.frame_class.linear (matrixEntry p i)

/-! ### The connection -/

/-- The product of a Sobolev field and a bounded field in the leaf metric. -/
theorem pairing_class {U W : ChartPoint → X} (hU : ∀ p, ClassH 0 a fun z => U z p)
    (hW : ∀ q, ClassC 0 a fun z => W z q) : ClassH 0 a fun z => B.g z (U z) (W z) :=
  (ClassH.sum Finset.univ fun p _ => ClassH.sum Finset.univ fun q _ =>
    ClassH.mul ((hW q).mul (h.metric_entry p q).bounded) (hU p)).congr
      fun z _ => metric_sum B z (U z) (W z)

/-- The derivative of the leaf metric on three bounded fields. -/
theorem symbol_class {U V W : ChartPoint → X} (hU : ∀ p, ClassC 0 a fun z => U z p)
    (hV : ∀ p, ClassC 0 a fun z => V z p) (hW : ∀ q, ClassC 0 a fun z => W z q) :
    ClassH 0 a fun z => fderiv ℝ (sliceForm B z.1) z.2 (U z) (V z) (W z) :=
  (ClassH.sum Finset.univ fun p _ => ClassH.sum Finset.univ fun q _ =>
    ClassH.sum Finset.univ fun r _ => ClassH.mul (((hU p).mul (hV q)).mul (hW r))
      ((h.metric_entry q r).partialH p)).congr
        fun _ hz => metric_derivative B hz _ _ _

/-- The spatial entries `(A_l)_{hi}`. -/
theorem rotation_entry (l i j : Fin 3) : ClassH 0 a fun z => B.A l.succ z i.succ j.succ := by
  have hX (i p : Fin 3) : ClassC 0 a fun z => (B.e i.succ z).2 p := (h.frame_entry p i).bounded
  have hs : Bel.ChartSmooth (window 0 a) fun y => (B.e j.succ y).2 :=
    (smooth_iff B.length).mpr (B.e_snd_smooth j)
  have h₁ (q : Fin 3) : ClassH 0 a fun z =>
      (∑ p, (B.e l.succ z).2 p • spacePartial p (fun y => (B.e j.succ y).2) z) q := by
    refine (ClassH.sum Finset.univ fun p _ => ClassH.mul (hX l p)
      ((h.frame_entry q j).partialH p)).congr fun z hz => ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => congrArg _
      (partial_linear hs (EuclideanSpace.proj q : X →L[ℝ] ℝ) hz p).symm
  refine ((h.pairing_class h₁ (hX i)).add (ClassH.mul (ClassC.const (1/2:ℝ))
    (((h.symbol_class (hX l) (hX j) (hX i)).add (h.symbol_class (hX j) (hX l) (hX i))).sub
      (h.symbol_class (hX i) (hX l) (hX j))))).congr fun z hz => ?_
  exact rotation_formula B hz l i j

/-- The entries `k(e_i,e_j)` of the second form. -/
theorem second_entry (i j : Fin 3) : ClassH 0 a (B.kk i j) := by
  have hX : ClassC 0 a fun z => (LowReference.frameArray B z.1 z.2)ᵀ :=
    h.frame_class.bounded.linear
      (LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap)
  refine ((ClassH.apply₂ product.flip h.frame_class.bounded (ClassH.apply₂ product hX
    h.second_class)).linear (matrixEntry i j)).congr fun z hz => ?_
  exact frame_second B z.1 z.2 i j

/-- The full lowered matrices `A_i` have smooth paths into every `H^m(dx)`. -/
theorem connection_entry (i : Fin 3) (α β : Fin 4) : ClassH 0 a (B.conn i.succ α β) := by
  have hk (j : Fin 3) : ClassH 0 a (B.conn i.succ 0 j.succ) :=
    (h.second_entry i j).congr fun z hz => by
      rw [B.kk_eq hz i j]
      change sign 0 * B.A i.succ z 0 j.succ = _
      rw [Connection.sign_zero, neg_one_mul]
  induction α using Fin.cases with
  | zero =>
    induction β using Fin.cases with
    | zero => exact ClassH.zero.congr fun z hz => B.conn_diag hz _ _
    | succ j => exact hk j
  | succ l =>
    induction β using Fin.cases with
    | zero => exact (hk l).neg.congr fun z hz => B.conn_skew hz _ _ _
    | succ j =>
      refine (h.rotation_entry i l j).congr fun z _ => ?_
      change sign l.succ * B.A i.succ z l.succ j.succ = _
      rw [Connection.sign_succ, one_mul]

/-- The acceleration entries `a_i = e_i(log n)` have smooth paths into every `H^m(dx)`. -/
theorem acceleration_entry (i : Fin 3) :
    ClassH 0 a fun z => fderivWithin ℝ (fun y => Real.log (B.n y)) (slab a) z (B.e i.succ z) := by
  refine (ClassH.mul h.reciprocal_class (ClassH.sum Finset.univ fun p _ =>
    ClassH.mul (h.frame_entry p i).bounded (h.lapse_class.partialH p))).congr fun z hz => ?_
  have hn := (((smooth_iff B.length).mp B.smooth_n).differentiableOn (by simp) z
    hz).hasFDerivWithinAt
  have hl := (hn.log (B.n_pos hz).ne').fderivWithin (B.unique z hz)
  have hd : fderivWithin ℝ B.n (slab a) z (B.e i.succ z) =
      ∑ p, (B.e i.succ z).2 p • spacePartial p B.n z := by
    rw [← direction_sum B.smooth_n hz, ← B.e_succ hz i]
  change fderivWithin ℝ (fun y => Real.log (B.n y)) (slab a) z (B.e i.succ z) =
    (B.n z)⁻¹ * ∑ p, (B.e i.succ z).2 p • spacePartial p B.n z
  rw [← hd]
  exact DFunLike.congr_fun hl (B.e i.succ z)

/-! ### The curvature -/

/-- The coefficient paths on the whole interval. -/
theorem coefficient_paths : Terminal.WindowBounds.CoefficientPaths 0 a (metricArray B)
    (fun t x => B.n (t,x)) (secondArray B) :=
  ⟨h.metric, h.inverse, h.lapse_path, h.reciprocal, h.metric_gradient, h.lapse_gradient, h.second⟩

omit h in
/-- The frame in the basis `(T,∂₁,∂₂,∂₃)` has the matrix `diag(1,E)`. -/
theorem frame_expansion {z : ChartPoint} (hz : z ∈ slab a) (α : Fin 4) :
    B.e α z = ∑ c, (Fin.cons (Fin.cons 1 fun _ => 0) fun p => Fin.cons 0 fun i =>
      (B.e i.succ z).2 p : Fin 4 → Fin 4 → ℝ) c α • mixedBasis B z c := by
  rw [Fin.sum_univ_succ]
  induction α using Fin.cases with
  | zero => simp [mixedBasis, B.e_zero hz]
  | succ i =>
    rw [B.e_succ hz i, space_sum]
    simp [mixedBasis]

/-- All 256 curvature entries of the frame have smooth paths into every `H^m(dx)`. -/
theorem curvature_entry (i : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ClassH 0 a (B.R i) := by
  let Q (z : ChartPoint) : Fin 4 → Fin 4 → ℝ :=
    Fin.cons (Fin.cons 1 fun _ => 0) fun p => Fin.cons 0 fun i => (B.e i.succ z).2 p
  have hQ (c α : Fin 4) : ClassC 0 a fun z => Q z c α := by
    induction c using Fin.cases with
    | zero =>
      induction α using Fin.cases with
      | zero => exact ClassC.const 1
      | succ i => exact ClassC.const 0
    | succ p =>
      induction α using Fin.cases with
      | zero => exact ClassC.const 0
      | succ i => exact (h.frame_entry p i).bounded
  have hR (α β c d : Fin 4) : ClassH 0 a fun z => B.four z (mixedBasis B z α)
      (mixedBasis B z β) (mixedBasis B z c) (mixedBasis B z d) :=
    (Terminal.WindowBounds.curvature_class B.length Subset.rfl h.coefficient_paths).linear
      (EuclideanSpace.proj (α,β,c,d))
  refine (ClassH.sum Finset.univ fun α _ => ClassH.sum Finset.univ fun β _ =>
    ClassH.sum Finset.univ fun c _ => ClassH.sum Finset.univ fun d _ =>
      ClassH.mul ((((hQ α i.1).mul (hQ β i.2.1)).mul (hQ c i.2.2.1)).mul (hQ d i.2.2.2))
        (hR α β c d)).congr fun z hz => ?_
  rw [Optical.Lapse.Fields.R, frame_expansion hz i.1, frame_expansion hz i.2.1,
    frame_expansion hz i.2.2.1, frame_expansion hz i.2.2.2]
  exact four_expand B z (mixedBasis B z) (Q z) _ _ _ _

end SpatialInput

end Curvature.Coulomb.TimeRecord
