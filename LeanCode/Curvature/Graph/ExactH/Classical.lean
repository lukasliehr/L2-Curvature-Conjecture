import Curvature.Graph.ExactH.Smooth

/-!
# The signed classical second form of a graph

The metric-compatibility identity differentiates the orthogonality
equations along the three parameter lines. Commuting the two
derivatives of the wave coordinates places time first in both
mixed terms. Only two derivatives of the height are used.

See `st:graph-a:exact-H`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

variable {G : MetricField} {Z : WaveMap} {z : Param} {p : Slope}
    {O : Set Einstein.X} {V : Set Param} {Ω : Set X} {f : X → ℝ} {x : X}

theorem metric_pair (hG : Chart.IsMetricOn G O) {Y N E : X → Einstein.X}
    (hy : Y x ∈ O) (hY : DifferentiableAt ℝ Y x)
    (hN : DifferentiableAt ℝ N x) (hE : DifferentiableAt ℝ E x)
    (he : (fun y => G (Y y) (N y) (E y)) =ᶠ[𝓝 x] fun _ => 0) (v : X) :
    -G (Y x) (fderiv ℝ N x v + Chart.christoffel G (Y x) (fderiv ℝ Y x v) (N x)) (E x) =
      G (Y x) (N x) (fderiv ℝ E x v + Chart.christoffel G (Y x) (fderiv ℝ Y x v) (E x)) := by
  have hd := (hG.smooth.contDiffAt (hG.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  have hm := (hd.hasFDerivAt.comp x hY.hasFDerivAt).clm_apply hN.hasFDerivAt
  have hj := (hm.clm_apply hE.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hj
  rw [hj,fderiv_const_apply,zero_apply] at hh
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    hG.compatible hy] at hh
  simp only [map_add,add_apply]
  linarith

def graph (f : X → ℝ) (x : X) : Param := (f x,x)

def immersion (Z : WaveMap) (f : X → ℝ) := Z ∘ graph f

theorem graph_derivative (hf : DifferentiableAt ℝ f x) (v : X) :
    fderiv ℝ (graph f) x v = (fderiv ℝ f x v,v) :=
  DFunLike.congr_fun (hf.hasFDerivAt.prodMk (hasFDerivAt_id x)).fderiv v

theorem immersion_derivative (hz : DifferentiableAt ℝ Z (f x,x)) (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) : fderiv ℝ (immersion Z f) x (axis i) = tangent Z (f x,x) (fderiv ℝ f x) i := by
  rw [immersion,fderiv_comp (f := graph f) _ hz (show DifferentiableAt ℝ (graph f) x from
    hf.prodMk differentiableAt_id),ContinuousLinearMap.comp_apply,graph_derivative hf]
  have hh : (fderiv ℝ f x (axis i),axis i) =
      ((0,axis i) : Param) + fderiv ℝ f x (axis i) • ((1,0) : Param) := by
    simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [hh,map_add,map_smul]
  rfl

theorem tangent_derivative (hz : ContDiffAt ℝ ∞ Z (f x,x)) (hf : ContDiffAt ℝ 2 f x)
    (i j : Fin 3) :
    fderiv ℝ (fun y => tangent Z (f y,y) (fderiv ℝ f y) j) x (axis i) +
      Chart.christoffel G (Z (f x,x)) (tangent Z (f x,x) (fderiv ℝ f x) i)
        (tangent Z (f x,x) (fderiv ℝ f x) j) =
    secondJet G Z (f x,x) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) i j := by
  let c := graph f
  let D := fderiv ℝ Z
  let B := fderiv ℝ D (c x)
  have hf' := hf.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ D (c x) := (hz.fderiv_right (by simp :
    (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ c x := hf'.prodMk differentiableAt_id
  have hd' := hd.hasFDerivAt.comp x hc.hasFDerivAt
  have h₁ := hd'.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (c := ((0,axis j) : Param)) x)
  have h₂ := hd'.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (c := ((1,0) : Param)) x)
  have hp := ((hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (c := axis j) x)
  have hder := DFunLike.congr_fun (h₁.add (hp.smul h₂)).fderiv (axis i)
  have he : fderiv ℝ c x (axis i) = ((0,axis i) : Param) +
      fderiv ℝ f x (axis i) • ((1,0) : Param) := by
    rw [graph_derivative hf']
    simp [Prod.smul_mk,Prod.mk_add_mk]
  have hsym : B (0,axis i) (1,0) = B (1,0) (0,axis i) :=
    hz.isSymmSndFDerivAt (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) _ _
  apply congrArg (· + Chart.christoffel G (Z (f x,x))
    (tangent Z (f x,x) (fderiv ℝ f x) i) (tangent Z (f x,x) (fderiv ℝ f x) j))
  refine hder.trans ?_
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,ContinuousLinearMap.smulRight_apply,
    smul_apply,he,map_add,map_smul]
  simp only [B,D,c,graph,timeVector,Function.comp_apply,zero_add] at hsym ⊢
  rw [hsym]
  module

theorem mean_eq_jetMean (hG : Chart.IsMetricOn G O) (ho : IsOpen Ω) (hV : IsOpen V)
    (hZ : ContDiffOn ℝ ∞ Z V) (hm : MapsTo Z V O)
    (ht : ∀ z ∈ V, G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hf : ContDiffOn ℝ 2 f Ω) (hgraph : ∀ x ∈ Ω, (f x,x) ∈ V)
    (hpos : ∀ x ∈ Ω, (induced G Z (f x,x) (fderiv ℝ f x)).PosDef) (hx : x ∈ Ω) :
    mean G Z f x = jetMean G Z (f x,x) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) := by
  let c := fun x => ((f x,x),fderiv ℝ f x)
  let N := fun y => normal G Z (f y,y) (fderiv ℝ f y)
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
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  let E := fun y => tangent Z (f y,y) (fderiv ℝ f y) j
  have he : DifferentiableAt ℝ E x :=
    ((tangent_smooth hV hZ hz j).differentiableAt (by simp)).comp (f := c) x hc
  have hp := metric_pair hG (Y := Y) (hm hz) hy hn he
    ((ho.eventually_mem hx).mono fun y hp =>
      normal_orthogonal hG (hm (hgraph y hp)) (hpos y hp) j) (axis i)
  unfold Y at hp
  rw [immersion_derivative hdZ (hd.differentiableAt (by norm_num))] at hp
  exact hp.trans (congrArg (G (Z (f x,x)) (N x)) (tangent_derivative hzz hd i j))

end Curvature.Graph
