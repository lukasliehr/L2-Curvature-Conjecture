import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Optical.AngularGeometry.SlabAmbient
import Curvature.Optical.AngularGeometry.SlabCurvature
import Curvature.Optical.AngularGeometry.SlabSpace
import Curvature.Optical.Lapse.Data

/-!
# The normal product of the provisional data

For `st:fd109-1:lapse-leaf`. The provisional lapse and metric form a vacuum maximal normal product
on `[0,s] × ℝ³`. In Cartesian coordinates its metric, connection, second form and curvature are
the ones of the data, the caps included.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Data

open AngularGeometry (NormalSlab)
open AngularGeometry.NormalSlab
open Atlas (coefficients)
open Bel (ChartPoint ChartSpace)
open Chart (Form Lin traceL traceL_eq_sum)
open ClosedData (coords productForm)
open Harmonic (X)
open Slab (side)
open scoped NormalFoliation

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {z : ChartPoint}

/-- The closed time interval of the data. -/
def times : Time.Domain := Time.Domain.closedInterval B.time.1

theorem mem_times {t : ℝ} : t ∈ B.times.carrier ↔ t ∈ Icc 0 s := Iff.rfl

theorem side_eq : side B.times.carrier X = slab s := rfl

theorem nonneg (hz : z ∈ slab s) (v : ChartSpace) : 0 ≤ B.g z v v :=
  (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans B.one)) (sq_nonneg _)).trans
    (B.comparison z hz v).1

private theorem smooth_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPoint → F}
    (hf : Bel.ChartSmooth (slab s) f) : Slab.Smooth (Icc 0 s) f := fun z hz => by
  obtain ⟨g,D,ho,hzD,hg,he⟩ := hf z hz
  exact Slab.germ_iff.mpr ⟨D,g,ho,hzD,hg,he⟩

/-- The normal product with the lapse and the metric of the data. -/
def product : NormalSlab B.times X X :=
  NormalSlab.ofSpace (by simp [X]) B.n B.g (smooth_of B.smooth_n) (smooth_of B.smooth_g)
    (fun _ hz => B.n_pos hz) (fun z hz => B.symmetric z hz) (fun _ hz => B.positive hz)

theorem product_n : B.product.n = B.n := rfl
theorem product_h (t : ℝ) (x : X) : B.product.h t x = B.g (t,x) := rfl
theorem product_metric (z : ChartPoint) : B.product.metric z = B.metric z := rfl
theorem product_T : B.product.T = B.T := rfl

/-- The preferred chart of space is the identity. -/
theorem chart_self (x : X) : chartAt X x = OpenPartialHomeomorph.refl X := rfl

theorem metricIn_self (x : X) : B.product.metricIn (chartAt X x) = B.metric := by
  funext z
  change productForm (B.n z) (coefficients (chartAt X x) (fun y => B.g (z.1,y)) z.2) = _
  rw [NormalSlab.coefficients_self]
  rfl

theorem ΓIn_self (x : X) : B.product.ΓIn (chartAt X x) = B.Γ := by
  funext z
  rw [NormalSlab.ΓIn,metricIn_self]
  rfl

theorem covIn_self (x : X) (Y : ChartPoint → ChartPoint) :
    B.product.covIn (chartAt X x) Y = B.derivative Y := by
  funext z
  rw [NormalSlab.covIn,ΓIn_self]
  rfl

theorem rep_self (x : X) (Y : ChartPoint → ChartPoint) : rep (chartAt X x) Y = Y := by
  funext z
  exact frame_preferred (E := X) (M := X) z (Y z)

/-- The covariant derivative of the product is the one of the data. -/
theorem product_cov (z : ChartPoint) (Y : ChartPoint → ChartPoint) :
    B.product.cov z Y = B.derivative Y z := by
  rw [NormalSlab.cov,rep_self,covIn_self]
  rfl

theorem product_k (z : ChartPoint) (u v : X) : B.product.k z u v = B.k z u v := by
  rw [NormalSlab.k_apply,product_cov]
  rfl

theorem product_Rop (z : ChartPoint) : B.product.Rop z = B.curvature z := by
  change B.product.RopIn (chartAt X z.2) (coords (chartAt X z.2) z) = _
  rw [NormalSlab.RopIn,ΓIn_self]
  rfl

theorem product_four (z X' Y Z W : ChartPoint) :
    B.product.four z X' Y Z W = B.four z X' Y Z W := by
  rw [NormalSlab.four,product_Rop]
  rfl

section Frame

theorem frame_succ (hz : z ∈ slab s) (i : Fin 3) :
    B.frame z i.succ = (0,(B.frame z i.succ).2) :=
  Prod.ext (B.spatial_time hz i) rfl

theorem spatial_ortho (hz : z ∈ slab s) (i j : Fin 3) :
    B.g z (B.frame z i.succ).2 (B.frame z j.succ).2 = if i = j then 1 else 0 := by
  have h := B.ortho z hz i.succ j.succ
  rw [ContinuousLinearMap.toBilinForm_apply,B.frame_succ hz i,B.frame_succ hz j,
    Fields.metric_apply] at h
  simpa using h

theorem spatial_independent (hz : z ∈ slab s) :
    LinearIndependent ℝ fun i : Fin 3 => (B.frame z i.succ).2 := by
  have h := (B.frame z).linearIndependent.comp Fin.succ (Fin.succ_injective 3)
  have he : (B.frame z ∘ Fin.succ) = LinearMap.inr ℝ ℝ X ∘ fun i : Fin 3 =>
      (B.frame z i.succ).2 := funext fun i => B.frame_succ hz i
  rw [he] at h
  exact h.of_comp (LinearMap.inr ℝ ℝ X)

/-- The spatial frame vectors on a leaf. -/
def leafFrame (hz : z ∈ slab s) : Basis (Fin 3) ℝ X :=
  basisOfLinearIndependentOfCardEqFinrank (B.spatial_independent hz) (by simp [X])

theorem leafFrame_apply (hz : z ∈ slab s) (i : Fin 3) :
    B.leafFrame hz i = (B.frame z i.succ).2 := by
  simp [leafFrame]

theorem leafFrame_ortho (hz : z ∈ slab s) :
    Observer.OrthoFrame (B.g z).toBilinForm (B.leafFrame hz) := fun i j => by
  rw [ContinuousLinearMap.toBilinForm_apply,leafFrame_apply,leafFrame_apply]
  exact B.spatial_ortho hz i j

/-- The leaves of the product are maximal, at the caps too. -/
theorem product_maximal : B.product.Maximal := fun p hp => by
  have hz : p ∈ slab s := ⟨hp,mem_univ _⟩
  have hi : (B.g p).IsInvertible := (B.product.riemannian p.1 hp).toSmoothMetric.invertible p.2
  rw [NormalSlab.mean,traceL_eq_sum _ (B.leafFrame hz)]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (B.maximal p hz)
  refine ((B.leafFrame_ortho hz).coord _ i).symm.trans ?_
  refine (DFunLike.congr_fun (hi.self_apply_inverse (B.product.k p (B.leafFrame hz i)))
    (B.leafFrame hz i)).trans ?_
  rw [product_k,leafFrame_apply]

/-- The product is a vacuum. -/
theorem product_vacuum : B.product.Vacuum := by
  rintro ⟨t,x⟩
  have ht : (t:ℝ) ∈ interior B.times.carrier := t.property
  have hz : ((t:ℝ),x) ∈ slab s := ⟨interior_subset ht,mem_univ _⟩
  have hb := B.ortho _ hz
  have h := (B.product.ambient.smooth.signed_traces (p := (t,x)) (b := B.frame ((t:ℝ),x))
    (ε := Connection.sign) Connection.sign_mul fun i j =>
      (B.product.ambient_metric (t,x) _ _).trans (hb i j)).1
  refine ContinuousMultilinearMap.ext fun v => ?_
  have hv : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  refine (h (v 0) (v 1)).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (B.vacuum _ hz (v 0) (v 1)))
  refine congrArg (Connection.sign i * ·) ?_
  exact (B.product.four_ambient (p := ((t:ℝ),x)) ht _ _ _ _).trans (B.product_four _ _ _ _ _)

end Frame
end Curvature.Optical.Lapse.Data
