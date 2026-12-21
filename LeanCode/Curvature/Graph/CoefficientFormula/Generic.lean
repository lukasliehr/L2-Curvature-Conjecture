import Curvature.Graph.ExactH

/-!
# Untraced and traced graph expressions

For `st:fd030-3:coefficients`, keep the full array in the initial
labels, before contraction with the inverse induced metric.
Its sign agrees entry by entry with the covariant derivative
of the future normal. All jets are evaluated in the open chart.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

abbrev FormArray := EuclideanSpace ℝ (Fin 3 × Fin 3)

def secondForm (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) (H : Hess) : FormArray :=
  WithLp.toLp 2 fun a => G (Z z) (normal G Z z p) (secondJet G Z z p H a.1 a.2)

theorem secondForm_length (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) (H : Hess) :
    ‖secondForm G Z z p H‖ ^ 2 = ∑ i, ∑ j, (secondForm G Z z p H (i,j)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]

theorem secondForm_trace (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) (H : Hess) :
    jetMean G Z z p H =
      ∑ i, ∑ j, (induced G Z z p)⁻¹ i j * secondForm G Z z p H (i,j) := rfl

variable {G : MetricField} {Z : WaveMap} {z : Param} {p : Slope} {x : X} {f : X → ℝ}
    {O : Set Einstein.X} {V : Set Param} {Ω : Set X}

theorem secondForm_classical (hG : Chart.IsMetricOn G O) (ho : IsOpen Ω) (hV : IsOpen V)
    (hZ : ContDiffOn ℝ ∞ Z V) (hm : MapsTo Z V O)
    (ht : ∀ z ∈ V, G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hf : ContDiffOn ℝ 2 f Ω) (hgraph : ∀ x ∈ Ω, (f x,x) ∈ V)
    (hpos : ∀ x ∈ Ω, (induced G Z (f x,x) (fderiv ℝ f x)).PosDef) (hx : x ∈ Ω)
    (i j : Fin 3) :
    let N := fun y => normal G Z (f y,y) (fderiv ℝ f y)
    let E := tangent Z (f x,x) (fderiv ℝ f x)
    secondForm G Z (f x,x) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) (i,j) =
      -G (Z (f x,x)) (fderiv ℝ N x (axis i) +
        Chart.christoffel G (Z (f x,x)) (E i) (N x)) (E j) := by
  intro N E
  let c := fun y => ((f y,y),fderiv ℝ f y)
  let Y := immersion Z f
  have hz := hgraph x hx
  have hd := hf.contDiffAt (ho.mem_nhds hx)
  have hc : DifferentiableAt ℝ c x := ((hd.differentiableAt (by norm_num)).prodMk
    differentiableAt_id).prodMk ((hd.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
      one_ne_zero)
  have hn : DifferentiableAt ℝ N x :=
    ((normal_smooth hG hV hZ hm ht hz (hpos x hx)).differentiableAt (by simp)).comp
      (f := c) x hc
  have hzz := hZ.contDiffAt (hV.mem_nhds hz)
  have hdZ := hzz.differentiableAt (by simp)
  have hy : DifferentiableAt ℝ Y x := hdZ.comp (f := graph f) x
    ((hd.differentiableAt (by norm_num)).prodMk differentiableAt_id)
  let F := fun y => tangent Z (f y,y) (fderiv ℝ f y) j
  have he : DifferentiableAt ℝ F x :=
    ((tangent_smooth hV hZ hz j).differentiableAt (by simp)).comp (f := c) x hc
  have hp := metric_pair hG (Y := Y) (hm hz) hy hn he
    ((ho.eventually_mem hx).mono fun y hp =>
      normal_orthogonal hG (hm (hgraph y hp)) (hpos y hp) j) (axis i)
  unfold Y at hp
  rw [immersion_derivative hdZ (hd.differentiableAt (by norm_num))] at hp
  exact (hp.trans (congrArg (G (Z (f x,x)) (N x)) (tangent_derivative hzz hd i j))).symm

theorem jetMean_smooth (hG : Chart.IsMetricOn G O) (hV : IsOpen V)
    (hZ : ContDiffOn ℝ ∞ Z V) (hm : MapsTo Z V O)
    (ht : ∀ z ∈ V, G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hz : z ∈ V) (hp : (induced G Z z p).PosDef) (H : Hess) :
    ContDiffAt ℝ ∞ (fun w : Param × Slope × Hess => jetMean G Z w.1 w.2.1 w.2.2)
      (z,p,H) := by
  let D := Param × Slope × Hess
  let a := (z,p,H)
  let c := fun w : D => (w.1,w.2.1)
  have hc : ContDiffAt ℝ ∞ c a := contDiffAt_fst.prodMk (contDiffAt_snd.fst)
  have he (i) := (tangent_smooth (p := p) hV hZ hz i).comp a (f := c) hc
  have hn := (normal_smooth hG hV hZ hm ht hz hp).comp a (f := c) hc
  have hi := (inverse_smooth hG hV hZ hm hz hp).comp a (f := c) hc
  have hg : ContDiffAt ℝ ∞ (fun w : D => G (Z w.1)) a :=
    ((hG.smooth.comp hZ hm).contDiffAt (hV.mem_nhds hz)).comp (f := Prod.fst) a contDiffAt_fst
  have hΓ : ContDiffAt ℝ ∞ (fun w : D => Chart.christoffel G (Z w.1)) a :=
    ((hG.smooth_christoffel.comp hZ hm).contDiffAt (hV.mem_nhds hz)).comp
      (f := Prod.fst) a contDiffAt_fst
  have hd := hZ.fderiv_of_isOpen hV (m := ∞) (by simp)
  have h₀ : ContDiffAt ℝ ∞ (fun w : D => timeVector Z w.1) a :=
    ((hd.contDiffAt (hV.mem_nhds hz)).comp (f := Prod.fst) a contDiffAt_fst).clm_apply
      contDiffAt_const
  have h₂ (u v : Param) :
      ContDiffAt ℝ ∞ (fun w : D => fderiv ℝ (fderiv ℝ Z) w.1 u v) a :=
    ((((hd.fderiv_of_isOpen hV (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).contDiffAt
      (hV.mem_nhds hz)).comp (f := Prod.fst) a contDiffAt_fst).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const
  have hq (i) : ContDiffAt ℝ ∞ (fun w : D => w.2.1 (axis i)) a :=
    contDiffAt_snd.fst.clm_apply contDiffAt_const
  have hH (i j) : ContDiffAt ℝ ∞ (fun w : D => w.2.2 (axis i) (axis j)) a :=
    (contDiffAt_snd.snd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  unfold jetMean
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hJ : ContDiffAt ℝ ∞ (fun w : D => secondJet G Z w.1 w.2.1 w.2.2 i j) a := by
    exact ((((((hH i j).smul h₀).add (h₂ _ _)).add ((hq j).smul (h₂ _ _))).add
      ((hq i).smul (h₂ _ _))).add (((hq i).mul (hq j)).smul (h₂ _ _))).add
        ((hΓ.clm_apply (he i)).clm_apply (he j))
  exact ((RicciCoordinates.coord i j).contDiff.contDiffAt.comp a hi).mul
    ((hg.clm_apply hn).clm_apply hJ)

end Curvature.Graph
