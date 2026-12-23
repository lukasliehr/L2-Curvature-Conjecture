import Curvature.ProductSlab.CapData.Basic
import Curvature.ProductSlab.SliceHessian

/-!
# The independent entries of the spatial frame connection

For Lemma `st:fd180-2:representation`. The entries `(A_i)_{αβ}`, `α < β`, of the lowered connection
matrices of the adapted frame form a smooth array on the closed slab. Its spatial slots are
`g(∇_{e_i}e_j,e_r)` for the connection of the slices. Its `L^∞L³` norm is at most the coefficient
bound of the fixed-face data, which uses all lowered entries.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (connection spatialConnectionSq)
open Chart (christoffel)
open Connection (lower upperSquares)
open Impulse (ShortChart)
open Optical.NormalizedPhase.Interval
open Restart.Completed (leafVolume)
open Strichartz.FixedFace (WaveData window_ae)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S)

/-- The spatial entries of the lowered connection matrices are those of the slice connection. -/
theorem slice_connection (r : W.J) (x : Space) (i j l : Fin 3) :
    D.form W r x (fderiv ℝ (fun y => D.leg W j (r,y)) x (D.leg W i (r,x)) +
      christoffel (D.form W r) x (D.leg W i (r,x)) (D.leg W j (r,x))) (D.leg W l (r,x)) =
        connection (D.setting W) i.succ (r,x) l.succ j.succ := by
  have L := slice_level (J := W.J) r
  have hl (k : Fin 3) (y : Space) :
      (D.setting W).leafE S₃ (slice r) k y = D.leg W k (r,y) :=
    slice_injective r y (((D.setting W).push_leafE L k y).trans
      ((D.frame_coordinate W k (r,y)).trans (slice_coordinate r y _).symm))
  have hY : ContDiff ℝ ∞ fun y => D.leg W j (r,y) :=
    contDiff_euclidean.mpr fun k => slice_contDiff (D.leg_smooth W j k) r
  have hm : CoordinateDensity.form (d := 3) (inducedField S₃ A (slice r) (D.metric W)) =
      D.form W r := congrArg (CoordinateDensity.form (d := 3)) (D.slice_metric W r)
  have h₁ := (D.setting W).leafDerivative_frame L x i j
  have h₂ := flat_derivative ((D.setting W).spatial L) hY x (D.leg W i (r,x))
  have h₃ : (D.setting W).leafE S₃ (slice r) j = fun y => D.leg W j (r,y) := funext (hl j)
  rw [hm] at h₂
  rw [h₃,hl i x] at h₁
  have h₄ : fderiv ℝ (fun y => D.leg W j (r,y)) x (D.leg W i (r,x)) +
      christoffel (D.form W r) x (D.leg W i (r,x)) (D.leg W j (r,x)) =
        ∑ m, (D.setting W).r i (r,x) m j • D.leg W m (r,x) := by
    refine h₂.symm.trans (h₁.trans (Finset.sum_congr rfl fun m _ => ?_))
    exact congrArg (fun v : Space => (D.setting W).r i (r,x) m j • v) (hl m x)
  have h₅ : connection (D.setting W) i.succ (r,x) l.succ j.succ =
      (D.setting W).r i (r,x) l j := by
    change Connection.sign l.succ * (D.setting W).A i.succ (r,x) l.succ j.succ = _
    rw [Connection.sign_succ,one_mul]
    rfl
  rw [h₄,h₅,map_sum,sum_apply]
  have hp (m : Fin 3) := D.leg_pair W m l (r,x)
  simp only [map_smul,smul_apply,smul_eq_mul]
  refine (Finset.sum_congr rfl fun m _ => congrArg ((D.setting W).r i (r,x) m j * ·)
    (hp m)).trans ?_
  simp

/-- The independent lowered entries `(A_i)_{αβ}`, `α < β`, as functions on `ℝ × ℝ³`, constant in
time outside `[0,S]`. -/
def entriesAt (z : Point 3) : FixedPhase.Entries :=
  WithLp.toLp 2 fun q => connection (D.setting D.full) q.1.succ (D.nearest z.1,z.2)
    q.2.val.1 q.2.val.2

theorem entriesAt_incl (q : D.full.J × Space) (i : Fin 3) (s : FixedPhase.Slot) :
    D.entriesAt (incl q) (i,s) = connection (D.setting D.full) i.succ q s.val.1 s.val.2 :=
  congrArg (fun r : D.J => connection (D.setting D.full) i.succ (r,q.2) s.val.1 s.val.2)
    (D.nearest_of D.full q.1)

theorem entriesAt_smooth : ContDiffOn ℝ ∞ D.entriesAt (strip 0 S) := by
  refine contDiffOn_euclidean.mpr fun q => strip_smooth D.full (f := fun z =>
    connection (D.setting D.full) q.1.succ z q.2.val.1 q.2.val.2) ?_ fun z =>
      D.entriesAt_incl z q.1 q.2
  exact (SmoothScalar.constant _).mul ((D.setting D.full).smooth_A q.1.succ q.2.val.1 q.2.val.2)

/-- The length of the array is the length of the independent spatial entries. -/
theorem norm_entriesAt (q : D.full.J × Space) :
    ‖D.entriesAt (incl q)‖ = spatialLen (D.setting D.full) q := by
  rw [EuclideanSpace.norm_eq,spatialLen,spatialConnectionSq,Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  have h (s : FixedPhase.Slot) : ‖D.entriesAt (incl q) (i,s)‖ ^ 2 =
      connection (D.setting D.full) i.succ q s.val.1 s.val.2 ^ 2 := by
    rw [D.entriesAt_incl,Real.norm_eq_abs,sq_abs]
  simp only [h]
  rw [upperSquares,← Fintype.sum_prod_type' (f := fun α β : Fin 4 => if α < β then
    connection (D.setting D.full) i.succ q α β ^ 2 else 0),← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun s : Fin 4 × Fin 4 => s.1 < s.2)
    (p := fun s => s.1 < s.2) (by simp)
      (fun s => connection (D.setting D.full) i.succ q s.1 s.2 ^ 2)).symm

end Framed

variable {S : ℝ} {D : Data S} {Λ K ε M η N : ℝ}

/-- The array of the independent entries contains the spatial connection slots of the slab. -/
theorem entries_connection (H : ShortChart D Λ K ε M η N) :
    H.slab.product.Connection D.entriesAt where
  smooth := D.entriesAt_smooth
  spatial {p} hp i r j h := by
    let q : D.full.J × Space := (⟨p.1,hp.1⟩,p.2)
    have hl (k : Fin 3) (y : Space) : D.legAt k (p.1,y) = D.leg D.full k (q.1,y) :=
      D.legAt_apply k (z := (p.1,y)) hp.1
    have hf : (fun y : Space => H.slab.product.leaf (p.1,y)) = D.form D.full q.1 := by
      funext y
      exact (H.slab_leaf (p.1,y)).trans (congrFun (D.leaf_eq D.full q.1) y)
    refine (D.entriesAt_incl q i (FixedPhase.spatialSlot h)).trans ?_
    refine (D.slice_connection D.full q.1 q.2 i j r).symm.trans ?_
    have hj : (fun y : Space => H.slab.product.e j (p.1,y)) = fun y => D.leg D.full j (q.1,y) :=
      funext (hl j)
    have he (k : Fin 3) : H.slab.product.e k p = D.leg D.full k (q.1,q.2) := hl k p.2
    unfold FixedPhase.Product.connection FixedPhase.Product.covariant FixedPhase.Product.d
    rw [hj,hf,he,he,he]
    exact congrArg (fun B : Chart.Form Space => B _ _) (congrFun hf p.2).symm

/-- The bound `‖A‖_{L^∞L³} ≤ KMε` for the independent entries. -/
theorem entries_mixed (h : WaveData D Λ K ε M η) (H : ShortChart D Λ K ε M η N) :
    H.slab.product.mixed ⊤ 3 D.entriesAt ≤ ENNReal.ofReal (K * (M * ε)) := by
  refine le_trans ?_ h.upper_coefficients.bound
  have h₁ : ∀ᵐ t ∂stripTime 0 S,
      H.slab.product.sliceNorm 3 D.entriesAt t ≤ D.coefficientSize D.full := by
    refine window_ae (W := D.full) ?_
    filter_upwards [ae_le_eLpNormEssSup (μ := D.full.dt)
      (f := fun r => D.norm D.full 2 (spatialLen (D.setting D.full)) r +
        D.norm D.full 3 (spatialLen (D.setting D.full)) r +
          D.norm D.full 6 (spatialLen (D.setting D.full)) r)] with t ht
    have h₂ : H.slab.product.sliceNorm 3 D.entriesAt t =
        D.norm D.full 3 (spatialLen (D.setting D.full)) t := by
      have hm : H.slab.product.μ t = D.μ (D.time D.full t) := H.slab_slice t
      rw [FixedPhase.Product.sliceNorm,hm,← eLpNorm_norm]
      exact congrArg (fun f : Space → ℝ => eLpNorm f 3 (D.μ (D.time D.full t)))
        (funext fun x => D.norm_entriesAt (t,x))
    rw [h₂]
    refine (le_add_self.trans le_self_add).trans (ht.trans ?_)
    unfold Framed.coefficientSize Framed.timeNorm
    rw [eLpNorm_exponent_top]
    refine le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add)))))
  rw [FixedPhase.Product.mixed,eLpNorm_exponent_top]
  exact essSup_le_of_ae_le _ h₁

end Curvature.ProductSlab
