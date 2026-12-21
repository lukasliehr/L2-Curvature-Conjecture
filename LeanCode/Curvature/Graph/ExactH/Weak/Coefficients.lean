import Curvature.Graph.ExactH.Jet
import Curvature.Graph.ExactH.Weak.Affine

/-!
# Affine coefficients of the graph trace

The dependence on a weak Hessian enters only through the multiple
of the time vector. All remaining terms use the first jet of the
height and derivatives of the smooth coordinate map and metric.

See `st:graph-a:exact-H`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)
open Green (LocalLp)

variable {Ω : Opens X} {p : ℝ≥0∞} {f : X → ℝ} {A A' : X → Slope} {H H' : X → Hess}
    {O : Set Einstein.X} {V : Set Param} {G : MetricField} {Z : WaveMap}

def principalCoeff (G : MetricField) (Z : WaveMap) (z : Param) (q : Slope) (i j : Fin 3) : ℝ :=
  (induced G Z z q)⁻¹ i j * G (Z z) (normal G Z z q) (timeVector Z z)

theorem secondJet_affine (G : MetricField) (Z : WaveMap) (z : Param) (q : Slope)
    (B : Hess) (i j : Fin 3) :
    secondJet G Z z q B i j =
      B (axis i) (axis j) • timeVector Z z + secondJet G Z z q 0 i j := by
  simp only [secondJet,zero_apply,zero_smul,zero_add,add_assoc]

theorem jetMean_affine (G : MetricField) (Z : WaveMap) (z : Param) (q : Slope) (B : Hess) :
    jetMean G Z z q B =
      (∑ i, ∑ j, principalCoeff G Z z q i j * B (axis i) (axis j)) + jetMean G Z z q 0 := by
  rw [jetMean,jetMean,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [secondJet_affine,map_add,map_smul,smul_eq_mul,principalCoeff]
  ring

def weakMean (G : MetricField) (Z : WaveMap) (f : X → ℝ) (H : X → Hess) (x : X) :=
  jetMean G Z (f x,x) (fderiv ℝ f x) (H x)

theorem jetMean_congr (G : MetricField) (Z : WaveMap)
    (h : WeakTwo Ω p f A H) (h' : WeakTwo Ω p f A' H') :
    weakMean G Z f H =ᵐ[volume.restrict (Ω : Set X)] weakMean G Z f H' :=
  h.expression_congr h' fun x => jetMean G Z (f x,x) (fderiv ℝ f x)

theorem jetMean_classical_ae (G : MetricField) (Z : WaveMap)
    (h : WeakTwo Ω p f A H) (hf : ContDiffOn ℝ 2 f Ω) :
    weakMean G Z f H =ᵐ[volume.restrict (Ω : Set X)]
      weakMean G Z f (fderiv ℝ (fderiv ℝ f)) :=
  jetMean_congr G Z h (.classical hf)

theorem jetMean_trace (h : WeakTwo Ω p f A H) (hf : ContDiffOn ℝ 2 f Ω)
    (he : ∀ x ∈ Ω, mean G Z f x =
      jetMean G Z (f x,x) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x)) :
    weakMean G Z f H =ᵐ[volume.restrict (Ω : Set X)] mean G Z f :=
  (jetMean_classical_ae G Z h hf).trans
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => (he _ hx).symm)

theorem jetMean_coefficients
    (hG : Chart.IsMetricOn G O) (ho : IsOpen V) (hZ : ContDiffOn ℝ ∞ Z V)
    (hm : MapsTo Z V O) (hf : ContDiffOn ℝ 1 f Ω)
    (hgraph : ∀ x ∈ Ω, (f x,x) ∈ V)
    (hn : ContinuousOn (fun x => normal G Z (f x,x) (fderiv ℝ f x)) Ω)
    (hi : ContinuousOn (fun x => (induced G Z (f x,x) (fderiv ℝ f x))⁻¹) Ω) :
    (∀ i j, ContinuousOn (fun x => principalCoeff G Z (f x,x) (fderiv ℝ f x) i j) Ω) ∧
    ContinuousOn (fun x => jetMean G Z (f x,x) (fderiv ℝ f x) 0) Ω := by
  let c := fun x => (f x,x)
  let q := fderiv ℝ f
  have hc : ContinuousOn c Ω := hf.continuousOn.prodMk continuousOn_id
  have hq : ContinuousOn q Ω := hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hz : MapsTo c (Ω : Set X) V := fun x hx => hgraph x hx
  have hx := hZ.continuousOn.comp hc hz
  have ha := hG.smooth.continuousOn.comp hx (hm.comp hz)
  have hg := hG.smooth_christoffel.continuousOn.comp hx (hm.comp hz)
  have h₁ := hZ.fderiv_of_isOpen ho (m := ∞) (by simp)
  have h₂ := (h₁.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn.comp hc hz
  have hD := h₁.continuousOn.comp hc hz
  have ht : ContinuousOn (fun x => timeVector Z (c x)) Ω := hD.clm_apply continuousOn_const
  have hE (i) : ContinuousOn (fun x => tangent Z (c x) (q x) i) Ω :=
    (hD.clm_apply continuousOn_const).add ((hq.clm_apply continuousOn_const).smul ht)
  have hB (u v : Param) : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ Z) (c x) u v) Ω :=
    (h₂.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hp (i) : ContinuousOn (fun x => q x (axis i)) Ω := hq.clm_apply continuousOn_const
  have hJ (i j) : ContinuousOn (fun x => secondJet G Z (c x) (q x) 0 i j) Ω := by
    simp only [secondJet,zero_apply,zero_smul,zero_add]
    exact (((((hB _ _).add ((hp j).smul (hB _ _))).add ((hp i).smul (hB _ _))).add
      (((hp i).mul (hp j)).smul (hB _ _))).add ((hg.clm_apply (hE i)).clm_apply (hE j)))
  have hb (i j) := (RicciCoordinates.coord i j).continuous.comp_continuousOn hi
  exact ⟨fun i j => (hb i j).mul ((ha.clm_apply hn).clm_apply ht),
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hb i j).mul ((ha.clm_apply hn).clm_apply (hJ i j))⟩

end Curvature.Graph
