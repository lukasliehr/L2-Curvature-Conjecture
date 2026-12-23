import Curvature.ProductSlab.Completed.StripFrame
import Curvature.ProductSlab.Completed.SmoothSizes

/-!
# The spatial part of the wave operator

For `st:fd160-1:path-limit`. The operator `Δφ + a·dφ` of the leaves is a combination of the
coordinate derivatives of first and second order with coefficients which are continuous on the
closed strip. The wave operator of a complex function which is smooth on the closed strip splits as
`□f = -T²f + Δf + a·df`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open _root_.Curvature.Sobolev (axis Gradient)
open Restart.Completed (inv cov cov_axis cov₂ cov₂_axis covariant covariant_entry differential
  leafHessian Graph slice_smooth apply_eq_sum)
open Wave (dx)
open Wave.Normal

variable {S : ℝ} (D : Framed S) {W : Window S} {lam K : ℝ}

namespace Framed

/-- The differential `d log n` of the slices of the lapse. -/
def logDiff (z : ℝ × Space) : Space →L[ℝ] ℝ :=
  (D.lapseAt z)⁻¹ • fderiv ℝ (fun y => D.lapseAt (z.1,y)) z.2

/-- The operator `Δu + a·du` at a point from the coordinate derivatives `P` and `H` of u. -/
def spatialOf (z : ℝ × Space) (P : Gradient 3 ℂ) (H : Gradient 3 (Gradient 3 ℂ)) : ℂ :=
  traceOf (D.leaf z.1 z.2) (covariant (D.leaf z.1) (fun _ => cov P) (fun _ => cov₂ H) z.2) +
    dotOf (D.leaf z.1 z.2) (D.logDiff z) (cov P)

/-- The coefficient of `∂_cu` in `Δu + a·du`. -/
def spatialCoeff (c : Fin 3) (z : ℝ × Space) : ℝ :=
  ∑ i, inv (D.leaf z.1 z.2) i c * D.logDiff z (axis i) - ∑ i, ∑ j, inv (D.leaf z.1 z.2) i j *
    Chart.christoffel (D.leaf z.1) z.2 (axis i) (axis j) c

variable {D}

theorem spatialOf_sum (z : ℝ × Space) (P : Gradient 3 ℂ) (H : Gradient 3 (Gradient 3 ℂ)) :
    D.spatialOf z P H = ∑ i, ∑ j, inv (D.leaf z.1 z.2) i j • H i j +
      ∑ c, D.spatialCoeff c z • P c := by
  have h₁ (i j : Fin 3) : covariant (D.leaf z.1) (fun _ => cov P) (fun _ => cov₂ H) z.2
      (axis i) (axis j) = H i j - ∑ c, Chart.christoffel (D.leaf z.1) z.2 (axis i) (axis j) c •
        P c := by
    rw [covariant_entry,cov₂_axis,cov_axis,apply_eq_sum (cov P)]
    exact congrArg (H i j - ·) (Finset.sum_congr rfl fun c _ => by rw [cov_axis])
  simp only [spatialOf,traceOf,dotOf,h₁,cov_axis,smul_sub,Finset.sum_sub_distrib,spatialCoeff,
    sub_smul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  have h₂ : ∑ i, ∑ j, (inv (D.leaf z.1 z.2) i j * D.logDiff z (axis i)) • P j =
      ∑ c, ∑ i, (inv (D.leaf z.1 z.2) i c * D.logDiff z (axis i)) • P c := Finset.sum_comm
  have h₃ : ∑ i, ∑ j, ∑ c, (inv (D.leaf z.1 z.2) i j *
        Chart.christoffel (D.leaf z.1) z.2 (axis i) (axis j) c) • P c =
      ∑ c, ∑ i, ∑ j, (inv (D.leaf z.1 z.2) i j *
        Chart.christoffel (D.leaf z.1) z.2 (axis i) (axis j) c) • P c :=
    (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h₂,h₃]
  abel

/-- The coefficients of the second derivatives are continuous on the closed strip. -/
theorem Cut.inverse_continuous (hc : D.Cut W lam K) (i j : Fin 3) :
    ContinuousOn (fun z : ℝ × Space => inv (D.leaf z.1 z.2) i j) (strip W.a W.b) :=
  (smooth_entry hc.normal.smooth_inverse i j).continuousOn

theorem logDiff_continuous (hc : D.Cut W lam K) :
    ContinuousOn D.logDiff (strip W.a W.b) :=
  ((D.lapseAt_smooth W).continuousOn.inv₀ fun _ hz => (hc.normal.n_pos hz).ne').smul
    (Restart.Completed.spatial_continuous (f := fun t x => D.lapseAt (t,x)) W.lt
      (D.lapseAt_smooth W))

theorem Cut.coeff_continuous (hc : D.Cut W lam K) (c : Fin 3) :
    ContinuousOn (D.spatialCoeff c) (strip W.a W.b) := by
  have hl (i : Fin 3) : ContinuousOn (fun z => D.logDiff z (axis i)) (strip W.a W.b) :=
    (logDiff_continuous hc).clm_apply continuousOn_const
  have hg (i j : Fin 3) : ContinuousOn (fun z : ℝ × Space =>
      Chart.christoffel (D.leaf z.1) z.2 (axis i) (axis j) c) (strip W.a W.b) :=
    (EuclideanSpace.proj c : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      ((hc.leafMetrics.christoffel_continuous.clm_apply continuousOn_const).clm_apply
        continuousOn_const)
  exact (continuousOn_finsetSum _ fun i _ => (hc.inverse_continuous i c).mul (hl i)).sub
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hc.inverse_continuous i j).mul (hg i j))

/-- The splitting of the wave operator of a real function in coordinate derivatives. -/
theorem Cut.split_real (hc : D.Cut W lam K) {f : ℝ × Space → ℝ}
    (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) {z : ℝ × Space} (hz : z ∈ strip W.a W.b) :
    hc.normal.wave f z = -hc.normal.vel (hc.normal.vel f) z +
      (∑ i, ∑ j, inv (D.leaf z.1 z.2) i j • dx (dx f j) i z +
        ∑ c, D.spatialCoeff c z • dx f c z) := by
  obtain ⟨t,x⟩ := z
  have ht : t ∈ Icc W.a W.b := hz.1
  have hs {g : ℝ × Space → ℝ} (hg : ContDiffOn ℝ ∞ g (strip W.a W.b)) (y : Space) :
      DifferentiableAt ℝ (fun y => g (t,y)) y :=
    (slice_smooth (f := fun t x => g (t,x)) hg ht).differentiable (by simp) y
  have h₁ (y : Space) (i : Fin 3) : fderiv ℝ (fun y => f (t,y)) y (axis i) = dx f i (t,y) :=
    (dx_slice (hs hf y) i).symm
  have h₂ (i j : Fin 3) : fderiv ℝ (fderiv ℝ fun y => f (t,y)) x (axis i) (axis j) =
      dx (dx f j) i (t,x) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ fun y => f (t,y)) x :=
      ((slice_smooth (f := fun t x => f (t,x)) hf ht).fderiv_right (m := ∞) (by simp)
        ).differentiable (by simp) x
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis (d := 3) j) x)).fderiv
    rw [dx_slice (hs (strip_dx hf j) x) i]
    have he : (fun y => dx f j (t,y)) = fun y => fderiv ℝ (fun y => f (t,y)) y (axis j) :=
      funext fun y => (h₁ y j).symm
    rw [he,h]
    simp
  rw [hc.wave_split hf ht x,add_assoc]
  refine congrArg (-hc.normal.vel (hc.normal.vel f) (t,x) + ·) ?_
  have h₃ (i j : Fin 3) : covariant (D.leaf t) (fderiv ℝ fun y => f (t,y))
      (fderiv ℝ (fderiv ℝ fun y => f (t,y))) x (axis i) (axis j) = dx (dx f j) i (t,x) -
        ∑ c, Chart.christoffel (D.leaf t) x (axis i) (axis j) c • dx f c (t,x) := by
    rw [covariant_entry,h₂,apply_eq_sum (fderiv ℝ (fun y => f (t,y)) x)]
    exact congrArg (dx (dx f j) i (t,x) - ·) (Finset.sum_congr rfl fun c _ => by rw [h₁])
  have h₄ : dotOf (D.leaf t x) ((D.lapseAt (t,x))⁻¹ • fderiv ℝ (fun y => D.lapseAt (t,y)) x)
      (fderiv ℝ (fun y => f (t,y)) x) =
        ∑ c, ∑ i, (inv (D.leaf t x) i c * D.logDiff (t,x) (axis i)) • dx f c (t,x) := by
    refine Eq.trans ?_ Finset.sum_comm
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [h₁]
      rfl
  have h₅ : ∑ i, ∑ j, ∑ c, (inv (D.leaf t x) i j *
        Chart.christoffel (D.leaf t) x (axis i) (axis j) c) • dx f c (t,x) =
      ∑ c, ∑ i, ∑ j, (inv (D.leaf t x) i j *
        Chart.christoffel (D.leaf t) x (axis i) (axis j) c) • dx f c (t,x) :=
    (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h₄]
  simp only [traceOf,h₃,smul_sub,Finset.sum_sub_distrib,spatialCoeff,sub_smul,Finset.sum_smul,
    Finset.smul_sum,smul_smul]
  rw [h₅]
  abel

section Complex

variable {a b Λ : ℝ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ × Space → E} {z : ℝ × Space}

theorem strip_timeD_congr (h : EqOn f g (strip a b)) (hz : z ∈ strip a b) :
    timeD a b f z = timeD a b g z :=
  derivWithin_congr (fun _ hs => h ⟨hs,mem_univ _⟩) (h hz)

theorem strip_dx_congr (h : EqOn f g (strip a b)) (hz : z ∈ strip a b) (i : Fin 3) :
    dx f i z = dx g i z :=
  congrArg (fun F : ℝ → E => deriv F 0) (funext fun _ => h ⟨hz.1,mem_univ _⟩)

theorem vel_clm (N : NormalMetric a b Λ) (hf : ContDiffOn ℝ ∞ f (strip a b)) (L : E →L[ℝ] F)
    (hz : z ∈ strip a b) : N.vel (fun q => L (f q)) z = L (N.vel f z) := by
  have h := timeD_clm N.lt isOpen_univ ⟨hz,mem_univ z⟩
    ((hf.mono inter_subset_left).differentiableOn (by simp)) L
  rw [NormalMetric.vel,NormalMetric.vel,h,map_smul]

theorem vel_contDiff (N : NormalMetric a b Λ) (hf : ContDiffOn ℝ ∞ f (strip a b)) :
    ContDiffOn ℝ ∞ (N.vel f) (strip a b) :=
  (N.smooth_n.inv fun _ hp => (N.n_pos hp).ne').smul
    ((smooth_timeD N.lt isOpen_univ (hf.mono inter_subset_left)).mono fun p hp => ⟨hp,mem_univ p⟩)

theorem strip_dx_clm (hab : a < b) (hf : ContDiffOn ℝ ∞ f (strip a b)) (L : E →L[ℝ] F)
    (hz : z ∈ strip a b) (i j : Fin 3) :
    dx (fun q => L (f q)) j z = L (dx f j z) ∧
      dx (dx (fun q => L (f q)) j) i z = L (dx (dx f j) i z) := by
  have hd {f : ℝ × Space → E} (hf : ContDiffOn ℝ ∞ f (strip a b)) :
      DifferentiableOn ℝ f (part a b univ) :=
    (hf.mono inter_subset_left).differentiableOn (by simp)
  have h₁ {q : ℝ × Space} (hq : q ∈ strip a b) : dx (fun q => L (f q)) j q = L (dx f j q) :=
    dx_clm isOpen_univ ⟨hq,mem_univ q⟩ (hd hf) L j
  have h₂ : ContDiffOn ℝ ∞ (dx f j) (strip a b) :=
    (smooth_dx hab isOpen_univ (hf.mono inter_subset_left) j).mono fun p hp => ⟨hp,mem_univ p⟩
  refine ⟨h₁ hz,(strip_dx_congr (fun q hq => h₁ hq) hz i).trans ?_⟩
  exact dx_clm isOpen_univ ⟨hz,mem_univ z⟩ (hd h₂) L i

end Complex

/-- The splitting `□f = -T²f + Δf + a·df` of the wave operator of a complex function. -/
theorem Cut.split_complex (hc : D.Cut W lam K) {f : ℝ × Space → ℂ}
    (hf : ContDiffOn ℝ ∞ f (strip W.a W.b)) {z : ℝ × Space} (hz : z ∈ strip W.a W.b) :
    hc.normal.wave f z = -hc.normal.vel (hc.normal.vel f) z +
      D.spatialOf z (WithLp.toLp 2 fun i => dx f i z)
        (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => dx (dx f j) i z) := by
  rw [spatialOf_sum]
  have h (L : ℂ →L[ℝ] ℝ) : L (hc.normal.wave f z) = L (-hc.normal.vel (hc.normal.vel f) z +
      (∑ i, ∑ j, inv (D.leaf z.1 z.2) i j • dx (dx f j) i z +
        ∑ c, D.spatialCoeff c z • dx f c z)) := by
    rw [← hc.normal.wave_clm isOpen_univ (hf.mono inter_subset_left) ⟨hz,mem_univ z⟩ L,
      hc.split_real (f := fun q => L (f q)) (L.contDiff.comp_contDiffOn hf) hz]
    have h₁ : hc.normal.vel (hc.normal.vel fun q => L (f q)) z =
        L (hc.normal.vel (hc.normal.vel f) z) := by
      rw [← vel_clm hc.normal (vel_contDiff hc.normal hf) L hz]
      exact congrArg ((hc.normal.n z)⁻¹ • ·)
        (strip_timeD_congr (fun q hq => vel_clm hc.normal hf L hq) hz)
    simp only [map_add,map_neg,map_sum,map_smul,h₁]
    simp only [(strip_dx_clm W.lt hf L hz _ _).2,(strip_dx_clm W.lt hf L hz 0 _).1]
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

theorem covariant_point {G : Space → Chart.Form Space} (U : Space → Space →L[ℝ] ℂ)
    (P : Space → Space →L[ℝ] Space →L[ℝ] ℂ) (x : Space) :
    covariant G (fun _ => U x) (fun _ => P x) x = covariant G U P x := rfl

/-- On the slices of an element of `E_*` the operator is the trace of the covariant Hessian and the
product of `d log n` with the differential. -/
theorem spatialOf_graph {θ : Ioc (0:ℝ) 1} (t : ℝ) (u : Graph θ) (x : Space) :
    D.spatialOf (t,x) ((Graph.position u).gradient x) (Graph.hessian u x) =
      traceOf (D.leaf t x) (leafHessian (D.leaf t) u x) +
        dotOf (D.leaf t x) (D.logDiff (t,x)) (differential (Graph.position u) x) := by
  have h := covariant_point (G := D.leaf t) (differential (Graph.position u))
    (fun x => cov₂ (Graph.hessian u x)) x
  unfold spatialOf leafHessian
  rw [← h]
  rfl

end Framed
end Curvature.ProductSlab
