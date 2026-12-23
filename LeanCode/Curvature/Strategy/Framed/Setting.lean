import Curvature.Connection.Connection.Length
import Curvature.Connection.Connection.Lowered
import Curvature.Geometry.SlabMetric.Curvature
import Curvature.Optical.Lapse.Leaf.Entries
import Curvature.Strategy.Framed.Basic

/-!
# The connection setting of a framed normal product

For `st:fm154-4:normal-data`. The metric and the adapted frame of a framed normal product define
the objects of `st:connection:setting` on the manifold `[0,s] × ℝ³` with its two time faces. The
connection entries, the curvature entries and the frame derivatives of the manifold are the ones
computed in Cartesian coordinates, at the time faces too.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Angular (Space)
open Bel (ChartPoint ChartSpace ChartSmooth)
open Connection (lower sign)
open NormalizedPhase.Interval
open NormalizedPhase.Product (cutClock cut_clock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

theorem chart_slab {s : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ChartPoint → F} (hf : ChartSmooth (slab s) f) : Slab.Smooth (Icc 0 s) f := fun z hz => by
  obtain ⟨g,D,ho,hzD,hg,he⟩ := hf z hz
  exact Slab.germ_iff.mpr ⟨D,g,ho,hzD,hg,he⟩

namespace Framed

variable {s : ℝ} (B : Framed s)

/-- The metric of the product as a metric with time faces. -/
def slabMetric : SlabMetric B.times where
  n := B.n
  h := B.g
  smooth_n := chart_slab B.smooth_n
  smooth_h := chart_slab B.smooth_g
  n_pos := B.n_pos
  h_symm hp := B.symmetric _ hp
  h_pos hp := B.positive hp

/-- The spacetime metric on `[0,s] × ℝ³`. -/
abbrev field : BilinearField A (B.times × Space) := B.slabMetric.field

theorem slab_smooth_T : Slab.Smooth (Icc 0 s) B.T := fun z hz =>
  (chart_slab B.smooth_n z hz).postcomp (a := fun r : ℝ => ((r⁻¹,0) : ChartPoint)) hz isOpen_ne
    (B.n_pos hz).ne' ((contDiffOn_id.inv fun _ h => h).prodMk contDiffOn_const)

variable {B} {q : B.times × Space}

theorem incl_slab (q : B.times × Space) : incl q ∈ slab s := incl_mem q

/-- The components of a tangent vector determine it. -/
def pull (q : B.times × Space) : ChartPoint ≃L[ℝ] TangentSpace A q :=
  (incl_invertible q).choose.symm

@[simp] theorem dι_pull (q : B.times × Space) (X : ChartPoint) : dι q (pull q X) = X := by
  have h := (incl_invertible q).choose_spec
  conv_lhs => rw [← h]
  exact (incl_invertible q).choose.apply_symm_apply X

/-- The Levi-Civita derivative of the manifold is the one of the slab. -/
theorem field_derivative {Y : ∀ q : B.times × Space, TangentSpace A q} {F : ChartPoint → ChartPoint}
    (hF : Slab.Smooth (Icc 0 s) F) (hY : ∀ q, dι q (Y q) = F (incl q)) (q : B.times × Space)
    (v : TangentSpace A q) :
    dι q (B.slabMetric.lorentzian.toSmoothMetric.vectorDerivative Y q v) =
      B.derivative F (incl q) (dι q v) :=
  SlabMetric.connection hF hY q v

/-- The curvature of the manifold is the one of the slab. -/
theorem field_four (q : B.times × Space) (u v z w : TangentSpace A q) :
    B.slabMetric.lorentzian.toSmoothMetric.four q u v z w =
      B.four (incl q) (dι q u) (dι q v) (dι q z) (dι q w) :=
  SlabMetric.four q u v z w

/-- The second form of the slices of the manifold is the one of the slab. -/
theorem field_second (q : B.times × Space) (u v : TangentSpace A q) :
    B.slabMetric.lorentzian.toSmoothMetric.secondForm (cutClock B.times) q u v =
      -B.metric (incl q) (B.derivative B.T (incl q) (dι q u)) (dι q v) := by
  rw [SmoothMetric.secondForm,SlabMetric.field_apply]
  exact congrArg (fun x => -B.metric (incl q) x (dι q v))
    (field_derivative (B.slab_smooth_T) B.slabMetric.normal_eq q u)

/-- The adapted frame on the manifold. -/
def fieldFrame (B : Framed s) (q : B.times × Space) : Basis (Fin 4) ℝ (TangentSpace A q) :=
  (B.frame (incl q)).map (pull q).toLinearEquiv

@[simp] theorem dι_frame (q : B.times × Space) (i : Fin 4) :
    dι q (B.fieldFrame q i) = B.e i (incl q) := by
  rw [show B.fieldFrame q i = pull q (B.frame (incl q) i) from Basis.map_apply _ _ _,dι_pull]
  rfl

/-- The metric and the adapted frame of a maximal product give the connection setting. -/
def setting (hm : B.Maximal) : Connection.Setting A B.field (cutClock B.times) where
  dim := B.slabMetric.temporal.dimension
  atlas := transitions
  metric := B.slabMetric.lorentzian
  orientation := B.slabMetric.temporal.orientation
  clock := cut_clock
  timelike := B.slabMetric.timelike
  past := B.slabMetric.temporal.negative_gradient_future
  levels := ProductSlab.product_levels B.times
  frame := B.fieldFrame
  orthonormal q i j := by
    refine (SlabMetric.field_apply _ _).trans ?_
    rw [dι_frame,dι_frame]
    exact B.ortho _ (incl_slab q) i j
  first q := (incl_invertible q).injective (by
    rw [B.slabMetric.normal_eq,dι_frame]
    exact B.adapted _ (incl_slab q))
  smooth i := SlabMetric.smooth_field (chart_slab (B.smooth_e i)) fun q => dι_frame q i
  maximal q := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hm _ (incl_slab q))
    refine (field_second q _ _).trans ?_
    rw [dι_frame,B.e_succ (incl_slab q),← B.k_pair]
    rfl

variable {hm : B.Maximal}

theorem dι_e (q : B.times × Space) (i : Fin 4) : dι q ((setting hm).e i q) = B.e i (incl q) :=
  dι_frame q i

/-- The connection matrices of the manifold are the ones of the slab. -/
theorem setting_Aform (q : B.times × Space) (v : TangentSpace A q) :
    (setting hm).Aform q v = B.Aform (incl q) (dι q v) := by
  ext i j
  refine ((setting hm).coord q _ i).trans ((congrArg (sign i * ·) ?_).trans
    (B.Aform_eq (incl_slab q) (dι q v) i j).symm)
  refine (SlabMetric.field_apply _ _).trans ?_
  rw [dι_e]
  exact congrArg (fun x => B.metric (incl q) x (B.e i (incl q)))
    (field_derivative (chart_slab (B.smooth_e j)) (fun q => dι_e q j) q v)

theorem setting_A (μ : Fin 4) (q : B.times × Space) :
    (setting hm).A μ q = B.A μ (incl q) := by
  rw [Connection.Setting.A,setting_Aform,dι_e]
  rfl

/-- The lowered entries agree. -/
theorem setting_conn (μ α β : Fin 4) (q : B.times × Space) :
    lower ((setting hm).A μ q) α β = B.conn μ α β (incl q) := by
  rw [setting_A]
  rfl

/-- Frame derivatives on the manifold are the ones within the slab. -/
theorem setting_D {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) (μ : Fin 4)
    (q : B.times × Space) : Connection.D A ((setting hm).e μ) (f ∘ incl) q =
      fderivWithin ℝ f (slab s) (incl q) (B.e μ (incl q)) := by
  have h := SlabMetric.restrict_deriv (P := B.slabMetric) (F := f) (q := q)
    ((hf _ (incl_slab q)).differentiableWithinAt (by simp)) ((setting hm).e μ q)
  rw [dι_e] at h
  exact h

variable (B) in
/-- The point of the manifold over a point of the slab, extended to all times. -/
def over (z : ChartPoint) : B.times × Space :=
  (⟨projIcc 0 s B.length.le z.1,Subtype.property _⟩,z.2)

theorem incl_over {z : ChartPoint} (hz : z ∈ slab s) : incl (B.over z) = z :=
  Prod.ext (congrArg Subtype.val (projIcc_of_mem B.length.le hz.1)) rfl

/-- The Coulomb condition of the setting is the one written in the frame. -/
theorem setting_coulomb : (setting hm).Coulomb ↔ B.Coulomb := by
  have h (q : B.times × Space) (j l : Fin 3) :
      ∑ i : Fin 3, Connection.D A ((setting hm).e i.succ)
          (fun q => lower ((setting hm).A i.succ q) j.succ l.succ) q -
        ∑ i : Fin 3, ∑ m : Fin 3, lower ((setting hm).A i.succ q) m.succ i.succ *
          lower ((setting hm).A m.succ q) j.succ l.succ =
      ∑ i : Fin 3, fderivWithin ℝ (B.conn i.succ j.succ l.succ) (slab s) (incl q)
          (B.e i.succ (incl q)) -
        ∑ i : Fin 3, ∑ m : Fin 3, B.conn i.succ m.succ i.succ (incl q) *
          B.conn m.succ j.succ l.succ (incl q) := by
    simp only [setting_conn]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => setting_D (B.conn_smooth _ _ _) _ q)
  rw [Connection.Setting.coulomb_lower]
  refine ⟨fun H z hz j l => ?_,fun H q j l => (h q j l).trans (H _ (incl_slab q) j l)⟩
  have := (h (B.over z) j l).symm.trans (H (B.over z) j l)
  rwa [incl_over hz] at this

/-- The length of the spacetime curvature for `𝐠 + 2T♭⊗T♭` is the length of the array of the
frame entries on the slab. -/
theorem setting_curvature (q : B.times × Space) :
    letI := IsManifold.of_le (I := A) (M := B.times × Space) (m := 1) (n := ∞) (by simp)
    (setting hm).metric.observerNorm ((setting hm).unit_zero q)
      ((setting hm).metric.toSmoothMetric.jetTensor 0 q) = √(∑ a, B.R a (incl q) ^ 2) := by
  letI := IsManifold.of_le (I := A) (M := B.times × Space) (m := 1) (n := ∞) (by simp)
  refine Eq.trans (Real.sqrt_sq (Real.sqrt_nonneg _)).symm (congrArg Real.sqrt ?_)
  refine ((setting hm).curvature_length q).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine congrArg (· ^ 2) ((field_four q _ _ _ _).trans ?_)
  rw [dι_e,dι_e,dι_e,dι_e]
  rfl

/-- The vacuum equation on the manifold. -/
theorem setting_vacuum (hv : B.Vacuum) : (setting hm).metric.Vacuum := by
  refine SlabMetric.vacuum (P := B.slabMetric) (ε := sign) Connection.sign_mul B.frame
    (fun z hz i j => B.ortho z hz i j) fun z hz X Y => ?_
  exact hv z hz X Y

end Framed

namespace NormalData

variable {s m : ℝ} (D : NormalData s m)

/-- The connection setting of `st:connection:setting` given by the metric and the frame. -/
def setting : Connection.Setting A D.field (cutClock D.times) := Framed.setting D.maximal

theorem setting_vacuum : D.setting.metric.Vacuum := Framed.setting_vacuum (hm := D.maximal) D.vacuum

theorem setting_coulomb : D.setting.Coulomb :=
  (Framed.setting_coulomb (hm := D.maximal)).mpr D.coulomb

end NormalData
end Curvature.Optical.Lapse
