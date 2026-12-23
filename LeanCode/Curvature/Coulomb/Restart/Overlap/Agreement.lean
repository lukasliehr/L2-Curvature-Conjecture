import Curvature.Coulomb.Restart.Overlap.LeafUniqueness
import Curvature.Coulomb.Restart.Overlap.NewFrame
import Curvature.Coulomb.Restart.Overlap.OldFrame
import Curvature.Coulomb.Restart.Overlap.TimeNorm
import Curvature.Coulomb.Restart.Overlap.Tolerance
import Curvature.Coulomb.Restart.WindowFamily

/-!
# Agreement on an actual Fermi overlap

Corollary `st:coulomb-restart:smooth-family:overlap`. On a maximal normal Coulomb window over
`[a,b]` let `‖Γ(t)‖_{H¹} ≤ γ₀(C_S,K)` for all `t`. Let `e` be a smooth adapted Coulomb frame on
`[a,s) × ℝ³`, `a < s < b`, with the spatial and temporal connection arrays `A` and `A₀`, and let the
frame `E` of the window be the Fermi transport of `e` from the initial leaf. If
`sup (‖A‖₂ + ‖dA‖₂) ≤ η ≤ η₀(C_S,K,C_*)` and `sup ‖A₀‖₄ < ∞` on `[a,s)`, then
`E(t) exp Φ(g(t),E(t)) = e(t)` for `a ≤ t < s`. The left side is a smooth frame on the whole window
and has the jets of `e` at the initial time.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Overlap

open Connection.Temporal (SlabFrame shapeTrace)
open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Restart (spatialArray)

local notation "I" => 𝓘(ℝ, X)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {a b s C_S K C_A : ℝ}

theorem prior_subset (hs : s ∈ Ioo a b) :
    (prior hs.1).carrier ⊆ (Time.Domain.closedInterval (hs.1.trans hs.2)).carrier :=
  fun _ ht => ⟨ht.1, ht.2.le.trans hs.2.le⟩

theorem prior_mem (hs : s ∈ Ioo a b) (r : prior hs.1) : r.val ∈ Icc a b :=
  prior_subset hs r.property

/-- The restriction of the product of a window to `[a,s) × ℝ³`. -/
def oldSlab (D : WindowData a b C_S K C_A) (hs : s ∈ Ioo a b) : SlabMetric (prior hs.1) :=
  shorter (D.slab (hs.1.trans hs.2)) (prior_subset hs)

/-- The matrix of the old frame in the normalized frame is `OᵀU`. -/
theorem relative_rotated {g : BilinearField I X} (E F : Fin 3 → X → X) (O : X → Mat₃) (x : X) :
    relative g (rotatedFrame E O) F x = (O x).transpose * relative g E F x := by
  ext i j
  rw [Matrix.mul_apply]
  change g x (∑ c, O x c i • E c x) (F j x) = _
  rw [map_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun c _ => congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (F j x))
    ((g x).map_smul (O x c i) (E c x))

/-- `|OᵀU - 1| ≤ |U - 1| + |O - 1|` for a rotation `O`. -/
theorem relative_defect {O U : Mat₃} (hO : O.transpose * O = 1) :
    ‖O.transpose * U - 1‖ ≤ ‖U - 1‖ + ‖O - 1‖ := by
  have h : O.transpose * U - 1 = O.transpose * ((U - 1) - (O - 1)) := by
    rw [sub_sub_sub_cancel_right, mul_sub, hO]
  have h' : O.transpose.transpose * O.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hO
  rw [h, InitialFrame.norm_rotation_mul h']
  exact norm_sub_le _ _

section Window

variable (D : WindowData a b C_S K C_A) (hs : s ∈ Ioo a b)
    (hm : ∀ p ∈ (D.slab (hs.1.trans hs.2)).slab, shapeTrace (D.slab (hs.1.trans hs.2)) p = 0)
    {e : Fin 3 → Event → X} (he : SlabFrame (oldSlab D hs) e)
    (hF : ∀ i, Leaf.Fermi (D.slab (hs.1.trans hs.2)) (Leaf.lift (D.E i)))
    (hi : ∀ i x, D.E i (a,x) = e i (a,x))
include hF hi

/-- The rotation from the Fermi frame to the old frame is in `L⁶` up to the identity. -/
theorem window_six (hA : ⨆ r : prior hs.1, eLpNorm (fun x : X =>
      (he.setting (maximal_shorter _ (prior_subset hs) hm)).temporalA (r,x)) 4
        (volumeMeasure (D.riemannian (prior_mem hs r))) < ⊤) (r : prior hs.1) :
    eLpNorm (fun x : X => relative (D.metric r.val) (D.frame r.val) (fun j x => e j (r.val,x)) x -
      1) 6 (volumeMeasure (D.riemannian (prior_mem hs r))) < ⊤ := by
  have hab := hs.1.trans hs.2
  obtain ⟨Λ, hΛ, hc⟩ := D.comparable
  have hr (r : prior hs.1) (x : X) := relative_orthogonal (D.riemannian (prior_mem hs r))
    (D.isFrame (prior_mem hs r)) (he.leaf r) x
  refine transition_six (P := D.slab hab) (K := prior hs.1) (E := D.E) (e := e) (a := a) (s := s)
    (t := r.val) rfl r.property (fun j => (familySmooth_iff hab).mp (D.smooth_E j)) hF he
      (maximal_shorter _ (prior_subset hs) hm) (fun t ht x => hr ⟨t, ht⟩ x) (fun x => ?_)
        (fun t ht x => D.lapse hab t (prior_subset hs ht) x) hΛ
          (fun r => D.riemannian (prior_mem hs r)) (fun r => hc _ (prior_mem hs r))
            (relative_smooth (D.riemannian (prior_mem hs r)) (D.isFrame (prior_mem hs r))
              (he.leaf r)).continuous hA r
  ext i j
  change D.h (a,x) (D.E i (a,x)) (e j (a,x)) = _
  rw [← hi j x, D.ortho a ⟨le_rfl, hab.le⟩ x i j, Matrix.one_apply]

/-- **Corollary** `st:coulomb-restart:smooth-family:overlap`, on one leaf. -/
theorem leaf_agreement {Cst : ℝ} (hCst : 0 < Cst)
    (hΓ : ∀ t (ht : t ∈ Icc a b), D.connectionNorm ht ≤ windowThreshold C_S K)
    (hc : (he.setting (maximal_shorter _ (prior_subset hs) hm)).Coulomb)
    {η : ℝ} (hη : η ∈ Icc 0 (tolerance C_S K Cst))
    (hA : ⨆ r : prior hs.1, (eLpNorm (spatialArray
        (he.setting (maximal_shorter _ (prior_subset hs) hm)) (slice r)) 2
          (volumeMeasure (D.riemannian (prior_mem hs r))) +
      eLpNorm (length (D.riemannian (prior_mem hs r)) (differential (spatialArray
        (he.setting (maximal_shorter _ (prior_subset hs) hm)) (slice r)))) 2
          (volumeMeasure (D.riemannian (prior_mem hs r)))) ≤ ENNReal.ofReal η)
    (hA₀ : ⨆ r : prior hs.1, eLpNorm (fun x : X =>
      (he.setting (maximal_shorter _ (prior_subset hs) hm)).temporalA (r,x)) 4
        (volumeMeasure (D.riemannian (prior_mem hs r))) < ⊤) (r : prior hs.1) :
    (fun j x => e j (r.val,x)) = D.normalizedFrame r.val := by
  have ht := prior_mem hs r
  have hγ := (hΓ _ ht).trans windowThreshold_le
  have hg := D.riemannian ht
  obtain ⟨q₂, q₃, q₄, q₅⟩ := slab_bounds he (maximal_shorter _ (prior_subset hs) hm) r
    (Leaf.induced (oldSlab D hs) r) hg (D.slice ht) (D.sobolev _ ht) hc hη.1
      (hη.2.trans (tolerance_le_half.trans (by norm_num))) ((le_iSup (fun r : prior hs.1 =>
        eLpNorm (spatialArray (he.setting (maximal_shorter _ (prior_subset hs) hm)) (slice r)) 2
          (volumeMeasure (D.riemannian (prior_mem hs r))) +
        eLpNorm (length (D.riemannian (prior_mem hs r)) (differential (spatialArray
          (he.setting (maximal_shorter _ (prior_subset hs) hm)) (slice r)))) 2
            (volumeMeasure (D.riemannian (prior_mem hs r)))) r).trans hA)
  obtain ⟨p₂, p₃, p₄⟩ := normalized_classes D ht (hΓ _ ht)
  have h₁ := window_six D hs hm he hF hi hA₀ r
  have h₂ := rotation_six D ht (hΓ _ ht)
  have hU : Continuous fun x : X => relative (D.metric r.val) (D.frame r.val)
      (fun j x => e j (r.val,x)) x - 1 :=
    ((relative_smooth hg (D.isFrame ht) (he.leaf r)).sub contDiff_const).continuous
  have h₆ : eLpNorm (defect (D.metric r.val) (D.normalizedFrame r.val) fun j x => e j (r.val,x)) 6
      (volumeMeasure hg) < ⊤ := by
    refine (eLpNorm_mono_real (g := (fun x : X => ‖relative (D.metric r.val) (D.frame r.val)
      (fun j x => e j (r.val,x)) x - 1‖) + fun x : X => ‖D.leafRotation r.val x - 1‖)
        fun x => ?_).trans_lt ((eLpNorm_add_le hU.norm.aestronglyMeasurable
          h₂.1.norm (by norm_num)).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩))
    · rw [defect_apply, show relative (D.metric r.val) (D.normalizedFrame r.val)
        (fun j x => e j (r.val,x)) x = _ from
          relative_rotated (D.frame r.val) _ (D.leafRotation r.val) x]
      exact relative_defect (gaugeRotation_orthogonal _ x)
    · rwa [eLpNorm_norm]
    · rw [eLpNorm_norm]
      exact h₂.2
  exact leaf_unique hg (D.slice ht) (D.sobolev _ ht) (D.exhausted _ ht)
    (D.normalizedFrame_frame ht hγ) (he.leaf r) p₂ q₂ p₃ q₃
      (D.normalizedConnection_divergence ht hγ) q₅ h₆
        (absorption D.one_le_S (hη.2.trans (tolerance_le D.one_le_S hCst)) p₄ q₄)

end Window

end Curvature.Coulomb.Overlap
