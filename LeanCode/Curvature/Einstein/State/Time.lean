import Curvature.Einstein.State.Calculus

/-!
# Lifting a time derivative in every Sobolev order

For the linear step and the iteration limit, pointwise time equations
are lifted using a single oriented primitive in each order. Applying a
spatial evaluation map gives the same time derivative on every jet.

See `st:fd029-3:jet-products`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {T t : ℝ} {k : ℕ∞} {u : Field V}

local notation "I" => (Icc (-T) T)
variable {l : ℕ∞} {v : Field V}

namespace Curve

variable (hu : Curve (Icc (-T) T) k u) (hv : Curve (Icc (-T) T) l v)
    (hd : ∀ s ∈ Icc (-T) T, ∀ x, HasDerivWithinAt (fun r => u r x) (v s x) (Icc (-T) T) s)

include hu hv hd

theorem point_increment (ht : t ∈ I) (x : Domain) :
    u t x = u 0 x + primitive v t x := by
  letI := FiniteDimensional.complete ℝ V
  have h0 : (0:ℝ) ∈ I := by constructor <;> linarith [ht.1,ht.2]
  have hs := uIcc_subset_Icc h0 ht
  symm
  apply eq_sub_iff_add_eq'.mp
  unfold primitive
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((hu.evaluate x).continuousOn.mono hs) _ ((hv.evaluate x).continuousOn.mono hs).intervalIntegrable
  intro r hr
  have hi := uIoo_subset_Ioo h0 ht hr
  exact ((hd r (Ioo_subset_Icc_self hi) x).hasDerivAt
    (Icc_mem_nhds hi.1 hi.2)).hasDerivWithinAt

theorem lift_increment (m : ℕ) (ht : t ∈ I) :
    hu.atOrder m t = hu.atOrder m 0 + hv.integrated m t := by
  have h0 : (0:ℝ) ∈ I := by constructor <;> linarith [ht.1,ht.2]
  symm
  apply hu.unique m ht
  rw [map_add]
  refine (Lp.coeFn_add _ _).trans (((hu.represents m h0).add (hv.integrated_repr m ht)).trans ?_)
  exact .of_forall fun x => (hu.point_increment hv hd ht x).symm

theorem time_jet (m : ℕ) (ht : t ∈ I) :
    HasDerivWithinAt (hu.atOrder m) (hv.atOrder m t) I t :=
  ((hv.integrated_deriv m ht).const_add (hu.atOrder m 0)).congr_of_mem
    (fun _ hs => hu.lift_increment hv hd m hs) ht

theorem increase (hT : 0 < T) : Curve I (l+1) u := by
  refine ⟨hu.continuous,fun m => ⟨hu.atOrder m,?_,fun _ ht => hu.represents m ht⟩⟩
  have h := integral_regular (hv.regular m) hT
  exact (contDiffOn_const (c := hu.atOrder m 0) |>.add h).congr
    fun _ ht => hu.lift_increment hv hd m ht

theorem derivative_jet (α : MultiIndex 3) (ht : t ∈ I) (x : Domain) :
    HasDerivWithinAt (fun s => jets α u s x) (jets α v t x) I t := by
  let m := (∑ i,α i) + 2
  let A := (BoundedContinuousFunction.evalCLM ℝ x : (Domain →ᵇ V) →L[ℝ] V).comp
    (jetMap (V := V) α m le_rfl)
  have he : A (hv.atOrder m t) = jets α v t x := congrFun (hv.jetMap_eq α m le_rfl ht) x
  rw [← he]
  exact (A.hasFDerivAt.comp_hasDerivWithinAt t (hu.time_jet hv hd m ht)).congr_of_mem
    (fun _ hs => (congrFun (hu.jetMap_eq α m le_rfl hs) x).symm) ht

end Curve
end Curvature.Einstein.Iteration
