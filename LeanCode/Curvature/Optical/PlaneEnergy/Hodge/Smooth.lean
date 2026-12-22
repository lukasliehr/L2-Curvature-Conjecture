import Curvature.Geometry.Temporal.Interior.Metric
import Curvature.Optical.PlaneEnergy.Connection
import Curvature.Optical.PlaneEnergy.Hodge.Pointwise

/-!
# Divergence, exterior derivative and curvature on the transported plane

For `st:fd109-2:face-hodge`. The curvature is half the scalar curvature of
the intrinsic section metric. In the identity chart it is a smooth function
of the first two space derivatives of the metric, up to both caps. The two
first order operators are contractions of the smooth section gradient.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X)
open Sharp.Frame (basis SlabField Smooth)
open Planar (Base strip)
open Heat.Plane (Comparable)
open Tensor (components metricNorm)
open Tensor.WeightedContractions (tracePair tracePair_components)
open PlaneHodge (alternate)

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {F : SlabField 0 (r+1)}

/-- Half the scalar curvature of the section metric. -/
def gauss (z : Base) : ℝ := PlaneHodge.gauss (H.P z.1).riemannian z.2

/-- The metric trace of the derivative with the first tensor slot. -/
def div (F : SlabField 0 (r+1)) : SlabField 0 r := fun z => tracePair (H.flat z) (H.gradient F z)

/-- The alternating part of the derivative with the first tensor slot. Both
orders of the two slots occur. On covectors this is the exterior derivative. -/
def ext (F : SlabField 0 (r+1)) : SlabField 0 (r+2) := fun z => alternate (H.gradient F z)

theorem ext_components (F : SlabField 0 (r+1)) (z : Base) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Basis κ ℝ X) (i j : κ) (I : Fin r → κ) :
    components e 0 (r+2) (H.ext F z) (Fin.elim0,Fin.cons i (Fin.cons j I)) =
      components e 0 (r+2) (H.gradient F z) (Fin.elim0,Fin.cons i (Fin.cons j I)) -
        components e 0 (r+2) (H.gradient F z) (Fin.elim0,Fin.cons j (Fin.cons i I)) :=
  PlaneHodge.alternate_jet e (H.gradient F z) i j I

/-- The divergence in any orthonormal basis of the section metric. -/
theorem div_ortho (F : SlabField 0 (r+1)) (z : Base) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Basis κ ℝ X) (he : ∀ i j, (H.P z.1).g z.2 (e i) (e j) = if i = j then 1 else 0)
    (I : Fin r → κ) :
    components e 0 r (H.div F z) (Fin.elim0,I) =
      ∑ i, components e 0 (r+2) (H.gradient F z) (Fin.elim0,Fin.cons i (Fin.cons i I)) :=
  PlaneHodge.trace_component (H.flat z) ((H.P z.1).symm z.2) e he (H.gradient F z) I

/-- The trace of a two-tensor in any orthonormal basis of the section metric. -/
theorem trace_ortho (A : SlabField 0 2) (z : Base) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Basis κ ℝ X) (he : ∀ i j, (H.P z.1).g z.2 (e i) (e j) = if i = j then 1 else 0) :
    tracePair (H.flat z) (A z) = 0 ↔ ∑ i, bilinear (A z) (e i) (e i) = 0 := by
  have h : components e 0 0 (tracePair (H.flat z) (A z)) (Fin.elim0,Fin.elim0) =
      ∑ i, bilinear (A z) (e i) (e i) := by
    rw [PlaneHodge.trace_component (H.flat z) ((H.P z.1).symm z.2) e he (A z) Fin.elim0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bilinear_apply,PlaneHodge.jet,Tensor.components_eq_evaluate]
    exact congrArg (value (A z)) (by funext k; fin_cases k <;> rfl)
  rw [← h]
  refine ⟨fun h₀ => by rw [h₀,map_zero]; rfl,fun h₀ => (components e 0 0).injective ?_⟩
  funext I
  rw [Subsingleton.elim I (Fin.elim0,Fin.elim0),map_zero]
  exact h₀

/-- On covectors the section metric drops out and the coordinate exterior
derivative remains. -/
theorem ext_exterior (w : SlabField 0 1) (z : Base) (i j : Fin 2) :
    components basis 0 2 (H.ext w z) (Fin.elim0,Fin.cons i (Fin.cons j Fin.elim0)) =
      fderiv ℝ (fun x => components basis 0 1 (w (z.1,x)) (Fin.elim0,Fin.cons j Fin.elim0)) z.2
          (basis i) -
        fderiv ℝ (fun x => components basis 0 1 (w (z.1,x)) (Fin.elim0,Fin.cons i Fin.elim0)) z.2
          (basis j) := by
  have h (a b : Fin 2) : components basis 0 2 (H.gradient w z)
      (Fin.elim0,Fin.cons a (Fin.cons b Fin.elim0)) =
      fderiv ℝ (fun x => components basis 0 1 (w (z.1,x)) (Fin.elim0,Fin.cons b Fin.elim0)) z.2
          (basis a) -
        ∑ k, basis.dualBasis k (Chart.christoffel (H.P z.1).g z.2 (basis a) (basis b)) *
          components basis 0 1 (w z) (Fin.elim0,Fin.cons k Fin.elim0) := by
    rw [← Tensor.insert_basis basis (H.gradient w z) a Fin.elim0,gradient,
      Sharp.Frame.spatial_insert]
    have hs := congrArg (fun M => M Fin.elim0 (Fin.cons b Fin.elim0))
      (Sharp.Frame.Spatial.spatial_array (H.P z.1) (fun x => w (z.1,x)) z.2 (basis a))
    have hu (k : Fin 2) : Function.update (Fin.cons b Fin.elim0 : Fin 1 → Fin 2) 0 k =
        Fin.cons k Fin.elim0 := Fin.update_cons_zero ..
    simpa only [Sharp.Frame.Spatial.array,Sharp.Frame.Spatial.directional,Matrix.of_apply,
      Tensor.covar_apply,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,add_zero,
      Finset.univ_unique,Finset.sum_singleton,Fin.default_eq_zero,Fin.cons_zero,hu,
      Sharp.Frame.Spatial.gamma,Tensor.frameMatrix_apply] using hs
  rw [H.ext_components,h,h,(H.P z.1).chart.christoffel_symm (mem_univ _) (basis i) (basis j)]
  ring

theorem ext_smooth (hf : Smooth s F) : Smooth s (H.ext F) := by
  intro I J
  have hj : Fin.cons (J 0) (Fin.cons (J 1) (Fin.tail (Fin.tail J))) = J := by
    funext a
    refine Fin.cases rfl (fun a => Fin.cases rfl (fun a => rfl) a) a
  rw [Subsingleton.elim I Fin.elim0,← hj]
  simp only [H.ext_components F _ basis]
  exact (H.gradient_smooth hf _ _).sub (H.gradient_smooth hf _ _)

theorem div_smooth (hf : Smooth s F) : Smooth s (H.div F) := by
  intro I J
  rw [Subsingleton.elim I Fin.elim0]
  have hb (i : Fin 2) : basis i = Sobolev.axis i := by simp [basis,Sobolev.axis]
  have hm (z : Base) : Matrix.of (fun i j => H.flat z (basis i) (basis j)) =
      (H.P z.1).matrix z.2 := by
    ext i j
    rw [Matrix.of_apply,hb,hb]
    rfl
  have hs (z : Base) : ∀ v w, H.flat z v w = H.flat z w v := (H.P z.1).symm z.2
  simp only [div,tracePair_components _ basis (hs _),hm]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (H.inverse_smooth i j).mul (H.gradient_smooth hf _ _)

/-- The intrinsic curvature is the coordinate one in the identity chart. -/
theorem gauss_chart (P : Comparable K) (x : X) :
    PlaneHodge.gauss P.riemannian x = Chart.scalarCurvature P.g x / 2 := by
  have h := P.riemannian.toSmoothMetric.scalar_eq (chartExtensions_of_smooth contMDiff_id)
    (Temporal.Interior.representative P.chart x)
  exact congrArg (· / 2) h

private theorem scalar_family {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}
    {g : V → E → Chart.Form E} {f : V → E}
    (hi : ContDiffOn ℝ ∞ (fun z => (g z (f z)).inverse) S)
    (hΓ : ContDiffOn ℝ ∞ (fun z => Chart.christoffel (g z) (f z)) S)
    (hd : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ (Chart.christoffel (g z)) (f z) :
      Chart.Lin E (Chart.Lin E (Chart.Lin E E)))) S) :
    ContDiffOn ℝ ∞ (fun z => Chart.scalarCurvature (g z) (f z)) S := by
  let L : Chart.Lin (Chart.Lin E (Chart.Lin E E))
      (Chart.Lin (Chart.Lin E E) (Chart.Lin E (Chart.Lin E E))) :=
    ((ContinuousLinearMap.compL ℝ E E E).precompR E).flip
  have hB := hd.add ((L.contDiff.comp_contDiffOn hΓ).clm_comp hΓ)
  have hR := hB.sub ((Chart.flipOp (E := E) (F := Chart.Lin E E)).contDiff.comp_contDiffOn hB)
  have h₁ := (Chart.flipOp (E := E) (F := Chart.Lin E E)).contDiff.comp_contDiffOn hR
  have h₂ : ContDiffOn ℝ ∞ (fun _ : V => Chart.flipOp (E := E) (F := E)) S := contDiffOn_const
  let C : Chart.Lin (Chart.Lin E (Chart.Lin E E)) (Chart.Lin E ℝ) :=
    ContinuousLinearMap.compL ℝ E (Chart.Lin E E) ℝ (Chart.traceL (E := E))
  have h₃ : ContDiffOn ℝ ∞ (fun _ : V => C) S := contDiffOn_const
  exact (Chart.traceL (E := E)).contDiff.comp_contDiffOn
    (hi.clm_comp (h₃.clm_comp (h₂.clm_comp h₁)))

theorem gauss_smooth : ContDiffOn ℝ ∞ H.gauss (strip s) := by
  have hΓ := H.christoffel_smooth
  have hd := Sharp.Frame.Slab.spatial (f := fun t => Chart.christoffel (H.P t).g) H.time.1 hΓ
  have hi : ContDiffOn ℝ ∞ (fun z : Base => ((H.P z.1).g z.2).inverse) (strip s) := by
    intro z hz
    have he : ContDiffAt ℝ ∞ (fun B : Chart.Form X => B.inverse) ((H.P z.1).g z.2) :=
      ((H.P z.1).chart.invertible z.2 (mem_univ _)).contDiffAt_map_inverse
    exact he.comp_contDiffWithinAt z (H.metric z hz)
  refine ((scalar_family (g := fun z : Base => (H.P z.1).g) (f := Prod.snd) hi hΓ
    hd).div_const 2).congr fun z _ => ?_
  exact gauss_chart (H.P z.1) z.2

end Curvature.Optical.PlaneEnergy
