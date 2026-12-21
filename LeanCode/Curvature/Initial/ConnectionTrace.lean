import Curvature.Initial.ConnectionTrace.Hessian
import Curvature.Initial.ConnectionTrace.Metric
import Curvature.Initial.ConnectionTrace.Leaf
import Curvature.Initial.FirstOrder.Metric.Array

/-!
# Connection on a graph of slope at most one

Lemma `st:x3-067:connection-trace`. The bound only uses the slope
and metric comparison at the point of evaluation. In particular
the same numerical constant works on every prefix and every cap.
-/

open Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Initial.ConnectionTrace

open Parabolic.Graph
open RicciCoordinates (Mat form grad)
open Sobolev (axis Domain)
open SpatialBounds (partialLength gammaChange gammaConnection induced Bγ)

variable {g : Field} {f : Label → ℝ} {w : Label}

theorem derivative (g : Field) (x : Ambient) (v : Ambient) :
    ‖fderiv ℝ g x v‖ ≤ partialLength g x * ‖v‖ := by
  refine ((fderiv ℝ g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((FirstOrder.Metric.op_le_gradient g x).trans_eq ?_) (norm_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg _),Sobolev.gradient_norm_sq]
  rfl

theorem metric_bound {J : Set ℝ} (hf : SpatialRegular J f) (hw : w ∈ strip J)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
    (h : EntireGraph.Comparable (g (Φ f w))) (hs : ‖slope f w‖ ≤ 1)
    (hf' : ContDiff ℝ ∞ (fun y => f (w.1,y))) (l i j : Fin 2) :
    |grad (induced g f w.1) w.2 l i j| ≤ 7784 * size g f w := by
  let G := g (Φ f w)
  let p := slope f w
  have ha := nonneg g f w
  have hu : form G (axis 2) (axis 2) ≤ 2 :=
    (h _).2.trans (by rw [Sobolev.norm_axis]; norm_num)
  have hc (a) : |form G (axis 2) (X p a)| ≤ 3 := cross (hp _) h hs hu a
  have hb (a b) : |hessian f w l a * form G (axis 2) (X p b)| ≤ 1296 * size g f w * 3 := by
    rw [abs_mul]
    exact mul_le_mul (hessian_bound hf hw hg hp h hs l a) (hc b) (abs_nonneg _) (by positivity)
  have hd : ‖euclideanOperator (fderiv ℝ g (Φ f w) (X p l))‖ ≤ size g f w * 2 :=
    (opNorm_le_frobenius _).trans ((derivative _ _ _).trans
      (mul_le_mul (le_add_of_nonneg_left (show 0 ≤ shape g f w from Real.sqrt_nonneg _))
        (X_le hs _) (norm_nonneg _) ha))
  have he := (form_bound (fderiv ℝ g (Φ f w) (X p l)) (X p i) (X p j)).trans
    (mul_le_mul hd (mul_le_mul (X_le hs i) (X_le hs j) (norm_nonneg _) (by norm_num))
      (by positivity) (by positivity))
  rw [formula hf hw hg hf',RicciCoordinates.form_symm
    (Matrix.isHermitian_iff_isSymm.mp (hp (Φ f w)).isHermitian) (X (slope f w) i) (axis 2)]
  refine (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add he (hb i j))) (hb j i)).trans_eq ?_)
  ring

theorem estimate {J : Set ℝ} (hf : SpatialRegular J f) (hw : w ∈ strip J)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
    (h : EntireGraph.Comparable (g (Φ f w))) (hs : ‖slope f w‖ ≤ 1)
    (hf' : ContDiff ℝ ∞ (fun y => f (w.1,y))) :
    ‖hessian f w‖ + Bγ g f w ≤ 450000 * (shape g f w + partialLength g (Φ f w)) := by
  have ha := nonneg g f w
  have hh : ‖hessian f w‖ ≤ 2592 * size g f w := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (matrix_sq (hessian_bound hf hw hg hp h hs)).trans_eq (by ring)
  have hb : gammaChange g f w ≤ 23352 * size g f w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (sum₂ fun l => matrix_sq (metric_bound hf hw hg hp h hs hf' l)).trans ?_
    nlinarith [sq_nonneg (size g f w)]
  have he := leaf hp h hs (smooth hg hf')
  change _ ≤ 450000 * size g f w
  unfold Bγ
  linarith

theorem graph {F : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
    (h : ∀ x, EntireGraph.Comparable (g x)) (hF : ContDiff ℝ ∞ F) (y : Plane)
    (hs : ‖slope (fun z => F z.2) (0,y)‖ ≤ 1) :
    ‖hessian (fun z => F z.2) (0,y)‖ + Bγ g (fun z => F z.2) (0,y) ≤
      450000 * (shape g (fun z => F z.2) (0,y) + partialLength g (point y (F y))) := by
  let u : Label → ℝ := fun z => F z.2
  have hu : ContDiffOn ℝ ∞ u (strip univ) := (hF.comp contDiff_snd).contDiffOn
  have hh (i) := spatial_regular_step isOpen_univ hu i
  have he (i j) := spatial_regular_step isOpen_univ (hh j).1 i
  have hf : SpatialRegular univ u :=
    ⟨hu.continuousOn,fun i => (hh i).2,fun i => (hh i).1.continuousOn,
      fun i j => (he i j).2,fun i j => (he i j).1.continuousOn⟩
  exact estimate (w := (0,y)) hf ⟨trivial,trivial⟩ hg hp (h _) hs hF

theorem on_prefix {k : Field} {b : ℝ} {dt : Label → ℝ}
    (hu : Continuity.Prefix b f dt) (hd : Local.SmoothData g k)
    (hw : w ∈ Continuity.box b) (h : EntireGraph.Comparable (g (Φ f w)))
    (hs : ‖slope f w‖ ≤ 1) :
    ‖hessian f w‖ + Bγ g f w ≤
      450000 * (SpatialBounds.thetaSize hu.cap g f dt w + partialLength g (Φ f w)) := by
  rw [← shape_eq hu hd hw]
  refine estimate hu.spatial_regular hw hd.metric hd.positive h hs ?_
  exact contDiffOn_univ.mp (hu.smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hy => ⟨(Continuity.box_mono hu.le_cap hw).1,hy⟩)

end Curvature.Initial.ConnectionTrace
