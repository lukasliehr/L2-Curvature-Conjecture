import Curvature.Optical.Bootstrap.Frame.Trace

/-!
# The common constants and all massive slice bounds

The two coordinate rotation components cost at most twice the
square root of the comparison ratio times the frame derivative.
The resulting uniform bounds hold separately on every slice.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ spatialField)
open Heat (Profiles)
open Heat.Parameter (Time)
open Sobolev (classicalGradient axis)
open Angular (Sphere Space)
open Planar (Geometry strip)
open ParallelFrame (boundCost)

variable {K₀ η s h t : ℝ} {p : Profiles} {C : Cutoff} {a b c d e : ℝ≥0∞}

def faceCost (K₀ : ℝ) :=
  max (K₀ + fieldCost K₀) ((1 + 2 * √(ratio K₀)) * planarCost K₀)

def weakCost (K₀ : ℝ) := CutTrace.constant (traceCost K₀)

def massiveCost (K₀ : ℝ) := 2 + K₀ + 4 * faceCost K₀ + weakCost K₀

theorem planar_le_faceCost (K₀ : ℝ) : planarCost K₀ ≤ faceCost K₀ :=
  (le_mul_of_one_le_left (zero_le_one.trans (one_le_planarCost K₀))
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * √(ratio K₀)))).trans (le_max_right _ _)

theorem one_le_faceCost (K₀ : ℝ) : 1 ≤ faceCost K₀ :=
  (one_le_planarCost _).trans (planar_le_faceCost _)

theorem weakCost_pos (K₀ : ℝ) : 0 < weakCost K₀ := CutTrace.constant_pos _

theorem massive_le (h₀ : 0 < K₀) :
    2 ≤ massiveCost K₀ ∧ K₀ ≤ massiveCost K₀ ∧
    4 * faceCost K₀ + weakCost K₀ ≤ massiveCost K₀ := by
  unfold massiveCost
  have hc := one_le_faceCost K₀
  have hw := weakCost_pos K₀
  exact ⟨by linarith, by linarith, by linarith⟩

theorem weak_le_massiveCost (h₀ : 0 < K₀) : weakCost K₀ ≤ massiveCost K₀ :=
  (le_add_of_nonneg_left (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_faceCost _)))).trans
    (massive_le h₀).2.2

theorem face_le_massiveCost (h₀ : 0 < K₀) : faceCost K₀ ≤ massiveCost K₀ :=
  (show faceCost K₀ ≤ 4 * faceCost K₀ + weakCost K₀ from
    by linarith only [one_le_faceCost K₀,weakCost_pos K₀]).trans (massive_le h₀).2.2

namespace Selection

variable (A : Selection C p K₀ h η s)

def rotationSize := xt s 2 ⊤ A.rotationList + xt s 4 ⊤ A.rotationList

theorem rotation_size :
    A.rotationSize ≤ ENNReal.ofReal (2*√(ratio K₀)) * A.broad.derivativeSize := by
  refine (add_le_add (A.rotation_mixed 2) (A.rotation_mixed 4)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_right (le_trans le_add_self le_self_add) _

theorem derivatives : A.broad.derivativeSize + A.rotationSize ≤
    ENNReal.ofReal (faceCost K₀ * η) := by
  have hn := A.positive.le
  refine (add_le_add_right A.rotation_size _).trans ?_
  rw [← one_add_mul]
  have hb : A.broad.derivativeSize ≤ ENNReal.ofReal (planarCost K₀ * η) :=
    A.broad.bounds.derivatives
  refine (mul_le_mul_right hb _).trans ?_
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)

theorem uniform : A.broad.uniformSize ≤ ENNReal.ofReal (faceCost K₀ * (h+η)) :=
  A.broad.bounds.uniform.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (planar_le_faceCost _) (add_nonneg A.input.ray.1 A.positive.le)))

theorem gradient_sum (t : Time s) :
    let G := Massive.atTime A.setting t
    eLpNorm (classicalGradient G.matrix) 2 volume +
      eLpNorm (classicalGradient G.frame) 2 volume ≤ A.broad.derivativeSize := by
  intro G
  have hm : G.matrix = fun x => A.gram (t,x) := by
    funext x
    ext i j
    change A.broad.γ (t,x) (axis i) (axis j) = (A.broad.P t).g x (axis i) (axis j)
    rw [A.broad.P_g t.property]
  rw [hm]
  have ht := t.property
  refine le_trans (add_le_add (A.metric_slice ht) (A.frame_slice ht)) ?_
  exact le_trans (le_trans (add_le_add_left le_self_add _) le_self_add) le_self_add

theorem rotation_sum (t : Time s) :
    let G := Massive.atTime A.setting t
    eLpNorm G.Γ 2 volume + eLpNorm G.Γ 4 volume ≤ A.rotationSize :=
  add_le_add (slice_mixed A.duration A.rotation_continuous t.property 2)
    (slice_mixed A.duration A.rotation_continuous t.property 4)

theorem first_bound (t : Time s) :
    (Massive.atTime A.setting t).first ≤ ENNReal.ofReal (massiveCost K₀ * η) := by
  have h₀ := zero_lt_one.trans_le A.input.one
  have hc := one_le_faceCost K₀
  have hw := weakCost_pos K₀
  have hn := A.positive
  have hk : CutTrace.size (-(1/2)) (Massive.atTime A.setting t).weightedGauss ≤
      ENNReal.ofReal (weakCost K₀ * η) := by
    rw [show (Massive.atTime A.setting t).weightedGauss =
      fun x => CutTrace.weightedGauss A.setting (t,x) from funext (Massive.atTime_weighted _ _)]
    refine le_trans ?_ (le_add_self.trans A.estimates.estimate)
    exact le_iSup₂_of_le t.val t.property le_add_self
  rw [Massive.Plane.first,add_assoc (_ + _) _ (eLpNorm _ 4 _)]
  refine (add_le_add ((add_le_add (A.gradient_sum t) (A.rotation_sum t)).trans A.derivatives)
    hk).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_trans
    (by linarith only [hc] : faceCost K₀ + weakCost K₀ ≤ 4*faceCost K₀ + weakCost K₀)
    (massive_le h₀).2.2) hn.le)

theorem slices (t : Time s) :
    (Massive.atTime A.setting t).Bounds (massiveCost K₀) h η := by
  have h₀ := zero_lt_one.trans_le A.input.one
  exact ⟨one_le_two.trans (massive_le h₀).1,A.input.ray,A.input.size,
    (A.close t).trans (A.uniform.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (face_le_massiveCost h₀)
        (add_nonneg A.input.ray.1 A.positive.le)))),A.first_bound t⟩

end Selection
end Curvature.Optical.Bootstrap
