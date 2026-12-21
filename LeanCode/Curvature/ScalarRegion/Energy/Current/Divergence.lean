import Curvature.ScalarRegion.Energy.Current.Regularity

/-!
# Product rule for the divergence on closed scalar cuts

For `st:fm187-1:cut-energy` the derivative is the within-domain
Fréchet derivative, including when a cut is supported on just one cap.
-/

open Filter Module Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.CutData
open Bel Chart

variable (R : CutData) {p : ChartPoint} {K : Type*} [Fintype K]

theorem div_congr (hp : p ∈ R.O) {X Y : ChartPoint → ChartPoint} (h : EqOn X Y R.O) :
    R.div X p = R.div Y p := by
  simp only [div,Region.D,fderivWithin_congr h (h hp),h hp]

theorem div_sub (hp : p ∈ R.O) {X Y : ChartPoint → ChartPoint}
    (hX : Germ R.O p X) (hY : Germ R.O p Y) :
    R.div (fun q => X q - Y q) p = R.div X p - R.div Y p := by
  have he : R.covariant (fun q => X q - Y q) p = R.covariant X p - R.covariant Y p := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [sub_apply,covariant_apply,Region.D,Region.connection,
      fderivWithin_fun_sub (R.unique p hp) (Germ.diff hX hp) (Germ.diff hY hp),map_sub]
    abel
  rw [div_trace,he,map_sub,div_trace,div_trace]

theorem div_sum (hp : p ∈ R.O) {X : K → ChartPoint → ChartPoint}
    (hX : ∀ i, Germ R.O p (X i)) :
    R.div (fun q => ∑ i, X i q) p = ∑ i, R.div (X i) p := by
  have he : R.covariant (fun q => ∑ i, X i q) p = ∑ i, R.covariant (X i) p := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [sum_apply,covariant_apply,Region.D,Region.connection,
      fderivWithin_fun_sum (R.unique p hp) (A := X) (fun i _ => Germ.diff (hX i) hp),
      map_sum,Finset.sum_add_distrib]
  rw [div_trace,he,map_sum]
  exact Finset.sum_congr rfl fun _ _ => (R.div_trace _ _).symm

theorem div_smul (hp : p ∈ R.O) {X : ChartPoint → ChartPoint} {f : ChartPoint → ℝ}
    (hf : Germ R.O p f) (hX : Germ R.O p X) :
    R.div (fun q => f q • X q) p = f p * R.div X p + fderivWithin ℝ f R.O p (X p) := by
  have he : R.covariant (fun q => f q • X q) p =
      f p • R.covariant X p + (fderivWithin ℝ f R.O p).smulRight (X p) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply,smul_apply,covariant_apply,
      Region.D,Region.connection,fderivWithin_fun_smul (R.unique p hp) (Germ.diff hf hp)
        (Germ.diff hX hp),map_smul,smul_add]
    abel
  rw [div_trace,he,map_add,map_smul,smul_eq_mul,div_trace]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight (fderivWithin ℝ f R.O p).toLinearMap (X p))

end Curvature.ScalarRegion.CutData
