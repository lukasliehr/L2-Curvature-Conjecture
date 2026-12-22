import Curvature.Strategy.Restrict
import Curvature.Strategy.Norms
import Curvature.Strategy.Datum
import Curvature.Introduction.Propagation.Normal
import Curvature.Geometry.IsometricPullbacks.Volume

/-!
# Leaves and measures of the restriction

For `st:strategyoftheproof:setting`. The full leaves of the restriction are the original
leaves with the same metric, second form and volume. The normal products agree with the
initial labels, and the positive spacetime volume is the restricted one.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Strategy.Slab

open TimeCut (Cut restricted)

local notation "S₃" => 𝓘(ℝ,Harmonic.X)
local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) {s : ℝ} (h₀ : 0 < s) (hs : s ≤ S.τ)

/-- The same time in the larger interval. -/
def instant (r : (S.restrict h₀ hs).J) : S.J :=
  (Time.Domain.closedInterval h₀).inclusion (S.window h₀ hs) r

/-- The leaves of the restriction. -/
def leaf (r : (S.restrict h₀ hs).J) :
    (S.restrict h₀ hs).Leaf r ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf (S.instant h₀ hs r) :=
  TimeCut.leafDiffeomorph (S.window h₀ hs) r

theorem inc_leaf (r : (S.restrict h₀ hs).J) (z : (S.restrict h₀ hs).Leaf r) :
    S.inc h₀ hs z.val = (S.leaf h₀ hs r z).val := rfl

theorem leaf_metric (r : (S.restrict h₀ hs).J) :
    inducedField S₃ S₃ (S.leaf h₀ hs r) (S.h (S.instant h₀ hs r)) = (S.restrict h₀ hs).h r :=
  ((S.cutting h₀ hs).leaf_isometry S.maximal.space (S.window h₀ hs) r).symm

/-- The differential of the leaf identification, seen in the original slab. -/
theorem leaf_tangent (r : (S.restrict h₀ hs).J) (z : (S.restrict h₀ hs).Leaf r)
    (u : TangentSpace S₃ z) :
    mfderiv A₄ A₄ (S.inc h₀ hs) z.val (mfderiv S₃ A₄ ((S.restrict h₀ hs).j r) z u) =
      mfderiv S₃ A₄ (S.j (S.instant h₀ hs r)) (S.leaf h₀ hs r z)
        (mfderiv S₃ S₃ (S.leaf h₀ hs r) z u) :=
  (S.cutting h₀ hs).leaf_deriv S.maximal.space (S.window h₀ hs) r z u

/-- The second fundamental forms agree. -/
theorem leaf_second (r : (S.restrict h₀ hs).J) :
    inducedField S₃ S₃ (S.leaf h₀ hs r) (S.k (S.instant h₀ hs r)) = (S.restrict h₀ hs).k r := by
  funext z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [inducedField_apply]
  have h := (S.maximal.space.ambient_second S.maximal.clock (S.instant h₀ hs r)
    (S.leaf h₀ hs r z) (mfderiv S₃ S₃ (S.leaf h₀ hs r) z u)
    (mfderiv S₃ S₃ (S.leaf h₀ hs r) z v)).2
  have h' := ((S.restrict h₀ hs).maximal.space.ambient_second (S.restrict h₀ hs).maximal.clock r
    z u v).2
  refine h.trans (Eq.trans ?_ h'.symm)
  have hT := S.restrict_derivative h₀ hs (S.smooth 0) ((S.restrict h₀ hs).smooth 0)
    (S.inc_frame h₀ hs 0) z.val (mfderiv S₃ A₄ ((S.restrict h₀ hs).j r) z u)
  rw [S.leaf_tangent h₀ hs] at hT
  have he : normal A₄ S.g S.t = S.e 0 := S.e_zero.symm
  have he' : normal A₄ (S.restrict h₀ hs).g (S.restrict h₀ hs).t = (S.restrict h₀ hs).e 0 :=
    (S.restrict h₀ hs).e_zero.symm
  rw [he,he',S.inc_metric h₀ hs]
  refine congrArg Neg.neg ?_
  exact congrArg₂ (fun a b => S.g (S.inc h₀ hs z.val) a b) hT.symm (S.leaf_tangent h₀ hs r z v).symm

/-- The leaf volumes agree. -/
theorem leaf_volume (r : (S.restrict h₀ hs).J) :
    MeasurePreserving (S.leaf h₀ hs r) ((S.restrict h₀ hs).μ r) (S.μ (S.instant h₀ hs r)) :=
  IsometricPullback.measure_preserving (S.leaf h₀ hs r) ((S.restrict h₀ hs).riemannian r)
    (S.riemannian (S.instant h₀ hs r)) (S.leaf_metric h₀ hs r) (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- The initial labels of the restriction. -/
def label : (S.restrict h₀ hs).Leaf (S.restrict h₀ hs).zero ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero :=
  S.leaf h₀ hs (S.restrict h₀ hs).zero

theorem label_volume : MeasurePreserving (S.label h₀ hs)
    ((S.restrict h₀ hs).μ (S.restrict h₀ hs).zero) (S.μ S.zero) :=
  S.leaf_volume h₀ hs (S.restrict h₀ hs).zero

/-- The normal products agree. -/
theorem inc_X {r : ℝ} (hr : r ∈ Icc 0 s) (z : (S.restrict h₀ hs).Leaf (S.restrict h₀ hs).zero) :
    S.inc h₀ hs ((S.restrict h₀ hs).X (r,z)) = S.X (r,S.label h₀ hs z) := by
  letI := (S.cutting h₀ hs).charts
  letI := (S.cutting h₀ hs).manifold
  let P := S.maximal.parametrization S.zero
  let Q := (S.cutting h₀ hs).parametrization S.maximal.space P (S.window h₀ hs)
  have ho : Temporal.Orbit A₄ (S.restrict h₀ hs).g (S.restrict h₀ hs).t
      (S.restrict h₀ hs).J.carrier fun u => P.restrict (S.window h₀ hs) (u,S.label h₀ hs z) :=
    Q.orbit (S.label h₀ hs z)
  have ht : (S.restrict h₀ hs).t z.val = 0 := z.property
  have h₁ : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,h₀.le⟩
  have hz : P.restrict (S.window h₀ hs) ((S.restrict h₀ hs).t z.val,S.label h₀ hs z) = z.val := by
    rw [ht]
    refine Subtype.val_injective ((P.restrict_val (S.window h₀ hs) h₁ _).trans ?_)
    exact (S.X_flow S.zero _).trans (congrArg (S.j S.zero) (S.flow_zero _))
  have h := (S.restrict h₀ hs).maximal.path_unique ho hz hr
  exact (congrArg (S.inc h₀ hs) h).trans (P.restrict_val (S.window h₀ hs) hr _)

/-- Spacetime integrals over the restriction. -/
theorem integral_inc {F : S.M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (S.inc h₀ hs p) ∂(S.restrict h₀ hs).dM = ∫⁻ p in S.cut s, F p ∂S.dM := by
  have hJ : Icc 0 s ∩ S.J.carrier = Icc 0 s := inter_eq_left.mpr (Icc_subset_Icc_right hs)
  have hn : Measurable fun p => ENNReal.ofReal (S.n p) :=
    S.n_smooth.mdifferentiable.continuous.measurable.ennreal_ofReal
  have hl {u : ℝ} (hu : u ∈ Icc 0 s) :
      ∫⁻ z, F (S.inc h₀ hs ((S.restrict h₀ hs).X (u,z))) *
        ENNReal.ofReal ((S.restrict h₀ hs).n ((S.restrict h₀ hs).X (u,z)))
          ∂(S.restrict h₀ hs).μ (S.restrict h₀ hs).zero =
      ∫⁻ z, F (S.X (u,z)) * ENNReal.ofReal (S.n (S.X (u,z))) ∂S.μ S.zero := by
    have hX : Measurable fun z : S.Leaf S.zero => S.X (u,z) :=
      (S.home.continuous.comp
        (Continuous.prodMk_right (⟨u,hu.1,hu.2.trans hs⟩ : S.J))).measurable
    refine Eq.trans (lintegral_congr fun z => ?_) ((S.label_volume h₀ hs).lintegral_comp
      (f := fun z => F (S.X (u,z)) * ENNReal.ofReal (S.n (S.X (u,z))))
      ((hF.comp hX).mul (hn.comp hX)))
    rw [S.restrict_n h₀ hs,S.inc_X h₀ hs hu]
  refine ((S.restrict h₀ hs).integral_product (F := fun p => F (S.inc h₀ hs p))
    (hF.comp (S.inc_embedding h₀ hs).continuous.measurable)).trans ?_
  rw [← lintegral_indicator (S.cut_measurable s),
    S.integral_product (hF.indicator (S.cut_measurable s))]
  refine (setLIntegral_congr_fun measurableSet_Icc fun u hu => hl hu).trans ?_
  rw [← hJ,← Measure.restrict_restrict measurableSet_Icc,← lintegral_indicator measurableSet_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have ht (z : S.Leaf S.zero) : S.t (S.X (u,z)) = u := S.t_X ⟨u,hu⟩ z
  by_cases h : u ∈ Icc 0 s
  · rw [indicator_of_mem h]
    refine lintegral_congr fun z => ?_
    rw [indicator_of_mem (show S.X (u,z) ∈ S.cut s by rw [cut,mem_preimage,ht]; exact h)]
  · rw [indicator_of_notMem h]
    refine (lintegral_zero.symm.trans (lintegral_congr fun z => ?_))
    rw [indicator_of_notMem (show S.X (u,z) ∉ S.cut s by rw [cut,mem_preimage,ht]; exact h),zero_mul]

/-- The spacetime volume of the restriction is the restricted volume. -/
theorem inc_volume :
    MeasurePreserving (S.inc h₀ hs) (S.restrict h₀ hs).dM (S.dM.restrict (S.cut s)) := by
  have hm := (S.inc_embedding h₀ hs).continuous.measurable
  refine ⟨hm,Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm]
  exact S.integral_inc h₀ hs hF

end Curvature.Strategy.Slab
