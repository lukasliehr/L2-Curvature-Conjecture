import Curvature.Harmonic.Gluing.Representation
import Curvature.Harmonic.MetricChange.Basic
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# Changes of coordinates in the glued chart

For `st:fd019-3:glued-metric`, use the actual transition between the
two maximal-atlas charts. Restriction leaves its ambient functions
unchanged. The full coordinate formula applies at each point, including
points represented by several different sample labels.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

open MetricChange (changed error jac jac_apply euclideanMetric_eq)
local notation "I" => 𝓘(ℝ, X)

/-- The two columns of the inverse transition evaluate the old metric
on the two coordinate directions of the new chart. -/
theorem metricMatrix_changed {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    {x z : OpenPartialHomeomorph N X} (hx : x ∈ maximalAtlas I ∞ N)
    (hz : z ∈ maximalAtlas I ∞ N) (g : BilinearField I N) {y : X}
    (hy : y ∈ z.target) (hu : z.symm y ∈ x.source) :
    metricMatrix z g y = changed (metricMatrix x g) (x ∘ z.symm) y := by
  obtain ⟨q,hq,rfl⟩ := z.surjOn hy
  rw [z.left_inv hq] at hu
  ext i j
  change Atlas.coefficients z g (z q) (Sobolev.axis i) (Sobolev.axis j) = _
  rw [Atlas.coefficients_transition hz hq hx hu, ← field_metricMatrix]
  simp only [RicciCoordinates.field,RicciCoordinates.form_apply,changed,
    Function.comp_apply,z.left_inv hq,Matrix.mul_apply,Matrix.transpose_apply,jac_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace EuclideanData

universe u v
variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A) (n : ℕ) (z : OpenPartialHomeomorph (M (D.start+n)) X)

/-- Restrict the input to the radius-s coordinate ball and the output
to the radius-four ball in the glued coordinates. -/
def gluedChart (a : A) : OpenPartialHomeomorph X X :=
  ((D.χ a n).symm.restrOpen (ball 0 s) isOpen_ball).trans
    (z.symm.restrOpen (ball 0 4) isOpen_ball).symm

theorem gluedChart_source (he : EqOn z (D.glued n) z.source) (a : A) :
    (D.gluedChart n z a).source =
      ball 0 s ∩ (D.χ a n).symm ⁻¹' (z.source ∩ D.glued n ⁻¹' ball 0 4) := by
  ext w
  let q := (D.χ a n).symm w
  change ((w ∈ (D.χ a n).target ∧ w ∈ ball 0 s) ∧ q ∈ z.source ∧ z q ∈ ball 0 4) ↔
    w ∈ ball 0 s ∧ q ∈ z.source ∧ D.glued n q ∈ ball 0 4
  constructor
  · rintro ⟨⟨_,hw⟩,hq,hy⟩
    exact ⟨hw,hq,by rwa [← he hq]⟩
  · rintro ⟨hw,hq,hy⟩
    exact ⟨⟨D.small_target a n hw,hw⟩,hq,by rwa [he hq]⟩

theorem gluedChart_agree (he : EqOn z (D.glued n) z.source) (a : A) :
    EqOn (D.localMap a n) (D.gluedChart n z a) (D.gluedChart n z a).source :=
  fun _ hw => (he hw.2.1).symm

/-- In forward coordinates, the metric error is the pullback of the
error in the single glued chart. -/
theorem gluedChart_forward (hz : z ∈ maximalAtlas I ∞ (M (D.start+n)))
    (he : EqOn z (D.glued n) z.source) (a : A) :
    EqOn (error (metricMatrix (D.χ a n) (g _)) (D.localMap a n))
      (fun x => (jac (D.localMap a n) x)ᵀ *
        (metricMatrix z (g _) (D.localMap a n x) - 1) * jac (D.localMap a n) x)
      (D.gluedChart n z a).source := by
  intro w hw
  have ht : D.localMap a n =ᶠ[𝓝 w] z ∘ (D.χ a n).symm :=
    (D.gluedChart_agree n z he a).eventuallyEq_of_mem ((D.gluedChart n z a).open_source.mem_nhds hw)
  have hj : jac (z ∘ (D.χ a n).symm) w = jac (D.localMap a n) w :=
    congrArg MetricChange.matrixOf (ht.fderiv_eq (𝕜 := ℝ)).symm
  have h := metricMatrix_changed hz (D.atlas a n) (g _) hw.1.1 hw.2.1
  rw [changed,hj,← ht.eq_of_nhds] at h
  dsimp only
  rw [error,Pi.sub_apply,h,euclideanMetric_eq,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]

/-- Every image uses the same metric and the same coordinates on the
target ball. No nonemptiness hypothesis on a chart overlap is needed. -/
theorem glued_charts (hz : z ∈ maximalAtlas I ∞ (M (D.start+n)))
    (hs : z.source = (hg _).spatialBall (p _) 8 ∩ D.glued n ⁻¹' ball 0 7)
    (ht : z.target = ball 0 7) (he : EqOn z (D.glued n) z.source)
    (hb : ∀ q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
      ∀ a w, w ∈ ball 0 s → (D.χ a n).symm w = q →
        ‖D.h a w‖ ≤ 33/4 ∧ w ∈ D.patch a) :
    ∃ χ : A → OpenPartialHomeomorph X X, (ball (0 : X) 4 ⊆ ⋃ a, (χ a).target) ∧
      ∀ a, (χ a).source ⊆ D.patch a ∧ (χ a).target ⊆ ball 0 4 ∧
        EqOn (D.localMap a n) (χ a) (χ a).source ∧
        ContDiffOn ℝ ∞ (χ a).symm (χ a).target ∧
        EqOn (metricMatrix z (g _) - 1)
          (changed (metricMatrix (D.χ a n) (g _)) (χ a).symm - 1) (χ a).target := by
  have hsub : z.source ⊆ closedBall (hg (D.start+n)) (p (D.start+n)) 8 :=
    fun _ hq => ⟨by norm_num,le_of_lt (hs.subset hq).1⟩
  refine ⟨D.gluedChart n z,?_,fun a => ⟨?_,fun _ hy => hy.1.2,D.gluedChart_agree n z he a,?_,?_⟩⟩
  · intro y hy
    have hy' : y ∈ z.target := ht.symm.subset (ball_subset_ball (by norm_num) hy)
    obtain ⟨a,w,hw,heq⟩ := D.represent n (hsub (z.map_target hy'))
    have hw' := D.small_target a n hw
    have hq : z.symm y ∈ (D.χ a n).source ∧ D.χ a n (z.symm y) ∈ ball 0 s := by
      rw [← heq,(D.χ a n).right_inv hw']
      exact ⟨(D.χ a n).map_target hw',hw⟩
    exact mem_iUnion.mpr ⟨a,⟨hy',hy⟩,hq⟩
  · intro w hw
    exact (hb _ (hsub hw.2.1) a w hw.1.2 rfl).2
  · apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_of_mem_maximalAtlas (D.atlas a n)).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hz).mono fun _ hy => hy.1.1) (fun _ hy => hy.2.1)
  · intro y hy
    exact congrArg (· - 1) (metricMatrix_changed (D.atlas a n) hz (g _) hy.1.1 hy.2.1)

end EuclideanData
end Curvature.Harmonic
