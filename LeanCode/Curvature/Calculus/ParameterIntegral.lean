import Curvature.Geometry.HarmonicBackground.Calculus
import Curvature.Parabolic.Path.Spatial

/-!
# All-order spatial differentiation of an interval integral

For `st:fm031-1:parameter-integral`, apply the first derivative theorem
on compact time sections to each spatial jet. The continuous linear
currying equivalence commutes with the Bochner integral, identifying
the answer in the full multilinear norm.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {U : Set E}

set_option backward.isDefEq.respectTransparency false in
theorem parameter_integral {f : E → ℝ → F} (ho : IsOpen U) (hab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry f) (U ×ˢ Icc a b))
    (hj : ∀ j : ℕ, ContinuousOn
      (fun z : E × ℝ => iteratedFDeriv ℝ j (fun y => f y z.2) z.1) (U ×ˢ Icc a b))
    (hd : ∀ j : ℕ, ∀ x ∈ U, ∀ t ∈ Icc a b,
      DifferentiableAt ℝ (iteratedFDeriv ℝ j (fun y => f y t)) x) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in a..b, f x t) U ∧
      ∀ j : ℕ, ∀ x ∈ U, iteratedFDeriv ℝ j (fun y => ∫ t in a..b, f y t) x =
        ∫ t in a..b, iteratedFDeriv ℝ j (fun y => f y t) x := by
  let A (j : ℕ) (x : E) (t : ℝ) := iteratedFDeriv ℝ j (fun y => f y t) x
  let G (j : ℕ) (x : E) := ∫ t in a..b, A j x t
  let C j := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F
  have hA (j) : ContinuousOn (Function.uncurry (A j)) (U ×ˢ Icc a b) := hj j
  have hD (j : ℕ) (x : E) (hx : x ∈ U) :
      HasFDerivAt (G j) (C j (G (j+1) x)) x := by
    let L : (E [×(j+1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] (E [×j]→L[ℝ] F)) := (C j).toContinuousLinearEquiv.toContinuousLinearMap
    have hi := (HarmonicBackground.section_continuous (hA (j+1)) hx).intervalIntegrable_of_Icc
      (μ := volume) hab
    change HasFDerivAt _ (L (∫ t in a..b, A (j+1) x t)) x
    erw [← ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) (F := E →L[ℝ] E [×j]→L[ℝ] F) L hi]
    refine HarmonicBackground.interval_parameter (D := fun y t => L (A (j+1) y t))
      ho hx hab (hA j) ?_ (L.continuous.comp_continuousOn (hA (j+1)))
    intro y hy t ht
    simpa only [A,L,C,iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,
      ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply] using! (hd j y hy t ht).hasFDerivAt
  let H := fun x => ∫ t in a..b, f x t
  have he (j : ℕ) : EqOn (iteratedFDeriv ℝ j H) (G j) U := by
    induction j with
    | zero =>
      intro x hx
      let L : F →L[ℝ] (E [×0]→L[ℝ] F) := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hi := (HarmonicBackground.section_continuous hc hx).intervalIntegrable_of_Icc
        (μ := volume) hab
      rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
      change L (∫ t in a..b, f x t) = _
      erw [← ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) (F := E [×0]→L[ℝ] F) L hi]
      unfold G A
      simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
      rfl
    | succ j ih =>
      intro x hx
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,
        (ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq,(hD j x hx).fderiv]
      exact (C j).symm_apply_apply _
  have hdiff (j : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ j H U) U :=
    (show DifferentiableOn ℝ (G j) U from
      fun x hx => (hD j x hx).differentiableAt.differentiableWithinAt).congr
        ((iteratedFDerivWithin_of_isOpen j ho).trans (he j))
  exact ⟨(contDiffOn_iff_continuousOn_differentiableOn ho.uniqueDiffOn).mpr
    ⟨fun j _ => (hdiff j).continuousOn,fun j _ => hdiff j⟩,fun j _ hx => he j hx⟩

open Parabolic (SpatialRegular spatialJet)

theorem spatial_parameter_integral {f : ℝ × E → F} (ho : IsOpen U) (hab : a ≤ b)
    (hf : SpatialRegular ⊤ (Icc a b ×ˢ U) f) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in a..b, f (t,x)) U ∧
      ∀ j : ℕ, ∀ x ∈ U, iteratedFDeriv ℝ j (fun y => ∫ t in a..b, f (t,y)) x =
        ∫ t in a..b, spatialJet j f (t,x) := by
  have hs : MapsTo Prod.swap (U ×ˢ Icc a b) (Icc a b ×ˢ U) := fun _ hz => ⟨hz.2,hz.1⟩
  exact parameter_integral (f := fun x t => f (t,x)) ho hab
    (hf.cont.comp continuous_swap.continuousOn hs)
    (fun j => (hf.continuous_jet j le_top).comp continuous_swap.continuousOn hs)
    (fun j x hx t ht => hf.diff_jet j (by simp) (t,x) ⟨ht,hx⟩)

end Curvature.Calculus
