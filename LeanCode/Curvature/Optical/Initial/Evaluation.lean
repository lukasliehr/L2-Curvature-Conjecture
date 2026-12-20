import Curvature.Optical.Initial.Paths
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Operator-norm evaluation of parameter jets

Steps 2 and 3 of Lemma 29.13 (`st:fd031-1:initial-derivatives`).
Evaluation on the finite set of basis tuples has a continuous linear
left inverse. Thus continuity and time differentiability of all the
components give those properties in the multilinear operator norm.
-/

open Filter Set Function Module
open scoped ContDiff Topology
open Curvature.Parabolic Curvature.CurveIntegral

noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Components

variable [FiniteDimensional ℝ E] {j : ℕ}

private abbrev Tuples (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :=
  Fin j → Fin (finrank ℝ E)

private def tuple (v : Tuples E j) (i : Fin j) : E := finBasis ℝ E (v i)

private def entries (j : ℕ) : (E [×j]→L[ℝ] E) →ₗ[ℝ] (Tuples E j → E) where
  toFun T v := T (tuple v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restore_entries (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) :
    ∃ L : (Tuples E j → E) →L[ℝ] (E [×j]→L[ℝ] E), ∀ T, L (entries j T) = T := by
  have hi : Function.Injective (entries (E := E) j) := by
    intro T S h
    have he : T.toMultilinearMap = S.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => finBasis ℝ E) (fun v => congrFun h v)
    exact ContinuousMultilinearMap.ext fun v => DFunLike.congr_fun he v
  obtain ⟨L, hl⟩ := (entries (E := E) j).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨L.toContinuousLinearMap, fun T => DFunLike.congr_fun hl T⟩

theorem continuousOn_jet_of_evaluations {X : Type*} [TopologicalSpace X] {D : Set X}
    {f : X → E [×j]→L[ℝ] E} (h : ∀ v, ContinuousOn (fun x => f x v) D) :
    ContinuousOn f D := by
  obtain ⟨L, hl⟩ := restore_entries E j
  have hc : ContinuousOn (fun x => entries j (f x)) D := continuousOn_pi.mpr fun v => h (tuple v)
  exact (L.continuous.comp_continuousOn hc).congr fun x _ => (hl (f x)).symm

theorem hasDerivWithinAt_jet_of_evaluations {f : ℝ → E [×j]→L[ℝ] E}
    {D : E [×j]→L[ℝ] E} {t : ℝ} {J : Set ℝ}
    (h : ∀ v, HasDerivWithinAt (fun s => f s v) (D v) J t) : HasDerivWithinAt f D J t := by
  obtain ⟨L, hl⟩ := restore_entries E j
  have hd : HasDerivWithinAt (fun s => entries j (f s)) (entries j D) J t :=
    hasDerivWithinAt_pi.mpr fun v => h (tuple v)
  have hc := L.hasFDerivAt.comp_hasDerivWithinAt t hd
  simpa only [Function.comp_def, hl] using hc

end Components

variable {a b : ℝ} {W : Set E} {k : ℕ∞} {Z : E → Path a b E} {z : ℝ × E → E}

theorem evaluated_jet (ho : IsOpen W) (hZ : ContDiffOn ℝ k Z W)
    (he : ∀ x ∈ W, ∀ t : Icc a b, Z x t = z (t, x))
    (j : ℕ) (hj : (j : ℕ∞) ≤ k) (t : Icc a b) {x : E} (hx : x ∈ W) (v : Fin j → E) :
    spatialJet j z (t, x) v = iteratedFDeriv ℝ j Z x v t := by
  let L : Path a b E →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  have h : (fun y => z (t, y)) =ᶠ[𝓝 x] L ∘ Z :=
    (ho.eventually_mem hx).mono fun y hy => (he y hy t).symm
  change iteratedFDeriv ℝ j (fun y => z (t, y)) x v = _
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds,
    L.iteratedFDeriv_comp_left (hZ.contDiffAt (ho.mem_nhds hx)) (by exact_mod_cast hj)]
  rfl

/-- Smooth dependence into the path space supplies continuous spatial
derivatives jointly with the closed time parameter. -/
theorem spatialRegular_of_paths [FiniteDimensional ℝ E] (hab : a ≤ b) (ho : IsOpen W)
    (hZ : ContDiffOn ℝ k Z W) (he : ∀ x ∈ W, ∀ t : Icc a b, Z x t = z (t, x)) :
    SpatialRegular k (Icc a b ×ˢ W) z where
  cont := by
    have hc : ContinuousOn (fun p : ℝ × E => Z p.2) (Icc a b ×ˢ W) :=
      hZ.continuousOn.comp continuous_snd.continuousOn fun _ hp => hp.2
    refine (hc.eval (continuous_projIcc (h := hab) |>.comp continuous_fst).continuousOn).congr ?_
    intro p hp
    dsimp only [Function.comp_apply]
    rw [projIcc_of_mem hab hp.1]
    exact (he _ hp.2 ⟨p.1, hp.1⟩).symm
  continuous_jet j hj := by
    apply continuousOn_jet_of_evaluations
    intro v
    have hc : ContinuousOn (iteratedFDeriv ℝ j Z) W :=
      fun x hx => ((hZ.contDiffAt (ho.mem_nhds hx)).continuousAt_iteratedFDeriv
        (by exact_mod_cast hj)).continuousWithinAt
    have hv : ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j Z p.2 v) (Icc a b ×ˢ W) :=
      ((ContinuousMultilinearMap.apply ℝ _ _ v).continuous.comp_continuousOn hc).comp
        continuous_snd.continuousOn (fun _ hp => hp.2)
    refine (hv.eval (continuous_projIcc (h := hab) |>.comp continuous_fst).continuousOn).congr ?_
    intro p hp
    dsimp only [Function.comp_apply]
    rw [projIcc_of_mem hab hp.1]
    exact evaluated_jet ho hZ he j hj ⟨p.1, hp.1⟩ hp.2 v
  diff_jet j hj p hp := by
    let L : Path a b E →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨p.1, hp.1⟩
    have h : ContDiffOn ℝ k (fun x => z (p.1, x)) W :=
      (L.contDiff.comp_contDiffOn hZ).congr (fun x hx => (he x hx ⟨p.1, hp.1⟩).symm)
    exact (h.contDiffAt (ho.mem_nhds hp.2)).differentiableAt_iteratedFDeriv (by exact_mod_cast hj)

end Curvature.Optical
