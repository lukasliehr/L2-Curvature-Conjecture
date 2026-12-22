import Curvature.Optical.Cylinder.Section

/-!
# Screen extensions at the cylinder caps

Evaluate the ambient derivative on test fields using the local
representatives in an extended chart. This retains the normal
component of each differentiated input for an arbitrary extension.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Cylinder.Data

open Tensor
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (A : Data I g t u s u₀)
    {O : Set M} {p : M} {q : ℕ} {F G : Cap.Ambient I M 0 q}
    {X : Fin q → ∀ y : M, TangentSpace I y}

local notation "β₀" => finBasis ℝ E
set_option backward.isDefEq.respectTransparency false

theorem along_value (hp : p ∈ O) (R : Cap.Rep (Cap.preferred A.atlas p) g β₀ F p)
    (Z : ∀ y : M, TangentSpace I y) (hX : ∀ i, Cartan.VectorSmoothOn I (X i) O) :
    value (Cap.along A.atlas g β₀ Z F p) (fun i => X i p) =
      Connection.D I Z (fun x => value (F x) (fun i => X i x)) p -
        ∑ i, value (F p) (Function.update (fun j => X j p) i
          (Cartan.cov A.metric.toSmoothMetric Z (X i) p)) := by
  letI := tangent_finite I p
  induction q with
  | zero =>
    have he : (fun x => value (F x) (fun i => X i x)) =
        (fun x => scalarEquiv _ (F x)) := by
      funext x
      letI := tangent_finite I x
      exact value_scalar _ _
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, he, value_scalar,
      Connection.External.scalar A.atlas R Z]
  | succ q ih =>
    let W : Cap.Ambient I M 0 q := fun x => Tensor.insert 0 (X 0 x) (F x)
    let Y : Fin q → (∀ y : M, TangentSpace I y) := fun i => X i.succ
    obtain ⟨_,_,h₀⟩ := hX 0 p hp p (mem_extChartAt_source _)
    have H := ih (F := W) (X := Y) (R.localInsert A.atlas h₀) (fun i => hX i.succ)
    have he : (fun x => value (W x) (fun i => Y i x)) =
        (fun x => value (F x) (fun i => X i x)) := by
      funext x
      letI := tangent_finite I x
      rw [show W x = _ from rfl, value_insert]
      exact congrArg (value (F x)) (Fin.cons_self_tail (fun i => X i x))
    have hu (i : Fin q) :
        value (W p) (Function.update (fun j => Y j p) i (Cartan.cov A.metric.toSmoothMetric Z (Y i) p)) =
        value (F p) (Function.update (fun j => X j p) i.succ (Cartan.cov A.metric.toSmoothMetric Z (X i.succ) p)) := by
      unfold W
      rw [value_insert, Fin.cons_update]
      exact congrArg (fun w => value (F p) (Function.update w i.succ
        (Cartan.cov A.metric.toSmoothMetric Z (X i.succ) p))) (Fin.cons_self_tail (fun j => X j p))
    have hi (B : Tensor (TangentSpace I p) 0 (q+1)) (v : TangentSpace I p) :
        value (Tensor.insert 0 v B) (fun j => Y j p) =
          value B (Function.update (fun j => X j p) 0 v) := by
      rw [value_insert]
      exact congrArg (value B) (by funext j; cases j using Fin.cases <;> simp [Y])
    rw [he] at H
    simp only [hu] at H
    unfold W at H
    rw [Cartan.along_insert A.atlas A.metric.toSmoothMetric R hp Z (hX 0)] at H
    have ha (R S : Tensor (TangentSpace I p) 0 q) (w : Fin q → TangentSpace I p) :
        value (R + S) w = value R w + value S w := map_add _ _ _
    rw [ha, hi, hi, Function.update_eq_self] at H
    rw [Fin.sum_univ_succ]
    linarith

theorem projected_on (F : Cap.Ambient I M 0 q) (w : Fin q → TangentSpace I p)
    (hw : ∀ i, w i ∈ (A.screen p).plane) :
    value (A.projected F p) w = value (F p) w := by
  letI := tangent_finite I p
  rw [projected,Screen.value_projectForm]
  exact congrArg (value (F p)) (funext fun i => (A.screen p).proj_eq (hw i))

theorem tensor_value (hp : p ∈ O) (ho : IsOpen O)
    (R : Cap.Rep (Cap.preferred A.atlas p) g β₀ (A.projected F) p)
    (Z : ∀ y : M, TangentSpace I y) (hX : ∀ i, Cartan.VectorSmoothOn I (X i) O)
    (hv : ∀ i, ∀ y ∈ O, X i y ∈ (A.screen y).plane) :
    value (A.tensorDerivative Z F p) (fun i => X i p) =
      Connection.D I Z (fun y => value (F y) (fun i => X i y)) p -
        ∑ i, value (F p) (Function.update (fun j => X j p) i
          (A.screenDerivative (X i) p (Z p))) := by
  letI := tangent_finite I p
  have heq : (fun y => value (A.projected F y) (fun i => X i y)) =ᶠ[𝓝 p]
      (fun y => value (F y) (fun i => X i y)) := by
    filter_upwards [ho.mem_nhds hp] with y hy using A.projected_on _ _ (fun i => hv i y hy)
  have ha : Connection.D I Z (fun y => value (A.projected F y) (fun i => X i y)) p =
      Connection.D I Z (fun y => value (F y) (fun i => X i y)) p :=
    DFunLike.congr_fun (heq.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (Z p)
  rw [tensorDerivative,A.projected_on _ _ (fun i => hv i p hp),A.along_value hp R Z hX,ha]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [projected,Screen.value_projectForm,Function.comp_update]
  have hw : (A.screen p).proj ∘ (fun j => X j p) = (fun j => X j p) :=
    funext fun j => (A.screen p).proj_eq (hv j p hp)
  rw [hw]
  rfl

theorem extension_difference (hp : p ∈ O) (ho : IsOpen O)
    (R : Cap.Rep (Cap.preferred A.atlas p) g β₀ (A.projected F) p)
    (S : Cap.Rep (Cap.preferred A.atlas p) g β₀ G p)
    (he : ∀ y ∈ O, ∀ v : Fin q → TangentSpace I y, (∀ i, v i ∈ (A.screen y).plane) →
        value (G y) v = value (F y) v)
    (Z : ∀ y : M, TangentSpace I y) (hX : ∀ i, Cartan.VectorSmoothOn I (X i) O)
    (hv : ∀ i, ∀ y ∈ O, X i y ∈ (A.screen y).plane) :
    value (Cap.along A.atlas g β₀ Z G p) (fun i => X i p) -
        value (A.tensorDerivative Z F p) (fun i => X i p) =
      -∑ i, value (G p - A.projected F p) (Function.update (fun j => X j p) i
        (A.metric.vectorDerivative (X i) p (Z p) - A.screenDerivative (X i) p (Z p))) := by
  letI := tangent_finite I p
  have heq : (fun y => value (G y) (fun i => X i y)) =ᶠ[𝓝 p]
      (fun y => value (A.projected F y) (fun i => X i y)) := by
    filter_upwards [ho.mem_nhds hp] with y hy
    rw [A.projected_on _ _ (fun i => hv i y hy)]
    exact he y hy _ (fun i => hv i y hy)
  have ha : Connection.D I Z (fun y => value (G y) (fun i => X i y)) p =
      Connection.D I Z (fun y => value (A.projected F y) (fun i => X i y)) p :=
    DFunLike.congr_fun (heq.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,ℝ))) (Z p)
  rw [tensorDerivative,A.projected_on _ _ (fun i => hv i p hp),
    A.along_value hp S Z hX,A.along_value hp R Z hX]
  rw [ha,sub_sub_sub_cancel_left,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w := Function.update (fun j => X j p) i (A.screenDerivative (X i) p (Z p))
  have hw (j) : w j ∈ (A.screen p).plane := by
    by_cases h : j = i
    · subst j
      rw [show w i = _ from Function.update_self _ _ _]
      exact (A.screen_valid p).proj_mem _
    · rw [show w j = _ from Function.update_of_ne h _ _]
      exact hv j p hp
  have hzero : value (G p - A.projected F p) w = 0 := by
    have hh := (he p hp _ hw).trans (A.projected_on F w hw).symm
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr hh)
  rw [value_update_sub,hzero,sub_zero]
  simp only [value,map_sub,neg_sub,Cartan.cov]

end Curvature.Optical.Cylinder.Data
