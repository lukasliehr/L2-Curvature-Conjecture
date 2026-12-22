import Curvature.Sharp.Frame.Core

/-!
# Continuity of the compact-test energies

Only the values and the first spatial derivatives of the metric and frame
vary continuously with the parameter. Lowering the Christoffel symbol in
the orthonormal frame avoids any need to differentiate an inverse in time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Heat.Parameter

open Sharp.Frame
open Sharp.Frame.Leaf (Test)
open Plane (X)
open Sobolev (Complexified axis)
open Sobolev.Complexified (embed)

variable {I : Type*} [TopologicalSpace I] {K : I → ℝ} {M : I → ℝ≥0∞}
variable {L : ∀ t, Leaf (K t) (M t)} {r : ℕ}

structure Joint (L : ∀ t, Leaf (K t) (M t)) : Prop where
  metric : Continuous (fun z : I × X => (L z.1).P.g z.2)
  dmetric : Continuous (fun z : I × X => fderiv ℝ (L z.1).P.g z.2)
  frame : ∀ i, Continuous (fun z : I × X => (L z.1).e z.2 i)
  dframe : ∀ i, Continuous (fun z : I × X => fderiv ℝ (fun y => (L z.1).e y i) z.2)

namespace Joint

variable (h : Joint L)
include h

theorem entry (i j : Fin 2) :
    Continuous (fun z : I × X => (L z.1).P.matrix z.2 i j) :=
  (h.metric.clm_apply continuous_const).clm_apply continuous_const

theorem density : Continuous (fun z : I × X => (L z.1).P.ρ z.2) := by
  simp only [Plane.Comparable.ρ,Matrix.det_fin_two]
  exact (((h.entry 0 0).mul (h.entry 1 1)).sub ((h.entry 0 1).mul (h.entry 1 0))).sqrt

theorem coframe (i j : Fin 2) :
    Continuous (fun z : I × X => (L z.1).P.coframe z.2 i j) := by
  have ha := (h.entry 0 0).sqrt
  have hn := fun z : I × X => (Real.sqrt_pos.mpr ((L z.1).P.pivot_pos z.2)).ne'
  fin_cases i <;> fin_cases j
  · exact ha
  · exact continuous_const
  · exact (h.entry 1 0).div ha hn
  · exact h.density.div ha hn

theorem read (i j : Fin 2) :
    Continuous (fun z : I × X => (L z.1).P.read z.2 i j) := by
  simp only [Plane.Comparable.read,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,
    Ring.inverse_eq_inv,Plane.Comparable.coframe_det]
  refine (h.density.inv₀ (fun z => ((L z.1).P.density_pos z.2).ne')).mul ?_
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h.coframe 1 1
  · exact (h.coframe 0 1).neg
  · exact (h.coframe 1 0).neg
  · exact h.coframe 0 0

theorem omega (v : X) (i j : Fin 2) :
    Continuous (fun z : I × X => (L z.1).omega z.2 v i j) := by
  simp only [Sharp.Frame.Leaf.omega,frameGradient,map_add,add_apply,
    fun z : I × X => (L z.1).P.chart.christoffel_lower (mem_univ z.2)]
  have hc : Continuous (fun _ : I × X => v) := continuous_const
  have a := (h.metric.clm_apply ((h.dframe j).clm_apply hc)).clm_apply (h.frame i)
  have b := ((h.dmetric.clm_apply hc).clm_apply (h.frame j)).clm_apply (h.frame i)
  have c := ((h.dmetric.clm_apply (h.frame j)).clm_apply hc).clm_apply (h.frame i)
  have d := ((h.dmetric.clm_apply (h.frame i)).clm_apply hc).clm_apply (h.frame j)
  exact a.add (continuous_const.mul ((b.add c).sub d))

theorem derivative (f : Test r) (v : X) :
    Continuous (fun z : I × X => (L z.1).derivative f z.2 v) := by
  have hf : Continuous (fun z : I × X => f z.2) := f.contDiff.continuous.comp continuous_snd
  have hd : Continuous (fun z : I × X => fderiv ℝ f z.2 v) :=
    ((f.contDiff.fderiv_right (m := ∞) (by simp)).continuous.comp
      continuous_snd).clm_apply continuous_const
  simp only [Sharp.Frame.Leaf.derivative_apply]
  refine hd.sub ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Sharp.Frame.Word r => ℝ)).comp (continuous_pi ?_)
  intro w
  change Continuous (fun z : I × X => Slot.action ((L z.1).omega z.2 v) (f z.2) w)
  simp only [Slot.action_apply]
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (h.omega v _ _).mul ((PiLp.continuous_apply 2 _ _).comp hf)

theorem gradient (f : Test r) :
    Continuous (fun z : I × X => (L z.1).gradLength f z.2) := by
  refine Continuous.norm ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => Complexified (ListSpace r))).comp
    (continuous_pi fun i => ?_)
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Plane.transform]
  exact continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (h.read i j)).smul
      (embed.continuous.comp (h.derivative f (axis j)))

end Joint

theorem gradient_zero {c : ℝ} {b : ℝ≥0∞} (P : Leaf c b) {f : Test r} {x : X}
    (hx : x ∉ tsupport f) : P.gradLength f x = 0 := by
  have he : P.derivative f x = 0 := by
    rw [Sharp.Frame.Leaf.derivative,fderiv_of_notMem_tsupport ℝ hx,
      image_eq_zero_of_notMem_tsupport hx,map_zero,sub_zero]
  unfold Sharp.Frame.Leaf.gradLength
  simp only [he,zero_apply,map_zero]
  exact (congrArg norm (map_zero (P.P.orthogonal x (Complexified (ListSpace r))))).trans norm_zero

end Curvature.Heat.Parameter
