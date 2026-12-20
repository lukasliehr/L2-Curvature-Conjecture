import Curvature.Parabolic.Path.First
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Spatial derivatives of a time-dependent field

Lemma 20.8, `st:fd022-1:path-substitution`. Differentiability in this
definition is imposed on the spatial slices alone. Operator-valued
derivatives are continuous jointly in position and time.
-/

open Filter Set
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def spatialJet (j : ℕ) (G : ℝ × E → F) (z : ℝ × E) : E [×j]→L[ℝ] F :=
  iteratedFDeriv ℝ j (fun x => G (z.1, x)) z.2

def spatialDeriv (G : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F :=
  fderiv ℝ (fun x => G (z.1, x)) z.2

/-- Order zero of the jet is canonically isometric to the target. -/
structure SpatialRegular (k : ℕ∞) (U : Set (ℝ × E)) (G : ℝ × E → F) : Prop where
  cont : ContinuousOn G U
  continuous_jet : ∀ j : ℕ, (j : ℕ∞) ≤ k → ContinuousOn (spatialJet j G) U
  diff_jet : ∀ j : ℕ, (j : ℕ∞) < k → ∀ z ∈ U,
    DifferentiableAt ℝ (iteratedFDeriv ℝ j (fun x => G (z.1, x))) z.2

variable {k : ℕ∞} {U : Set (ℝ × E)} {G : ℝ × E → F}

theorem spatialJet_zero (G : ℝ × E → F) (z : ℝ × E) :
    spatialJet 0 G z = (continuousMultilinearCurryFin0 ℝ E F).symm (G z) := by
  simp only [spatialJet, iteratedFDeriv_zero_eq_comp, Function.comp_apply]

theorem SpatialRegular.continuous_deriv (h : SpatialRegular k U G) (hk : 1 ≤ k) :
    ContinuousOn (spatialDeriv G) U := by
  let e := continuousMultilinearCurryFin1 ℝ E F
  have hc := e.continuous.comp_continuousOn (h.continuous_jet 1 (by simpa using hk))
  refine hc.congr fun z _ => ?_
  ext x
  simp [spatialJet, spatialDeriv, e]

theorem SpatialRegular.hasFDerivAt (h : SpatialRegular k U G) (hk : 1 ≤ k) (z : ℝ × E)
    (hz : z ∈ U) : HasFDerivAt (fun x => G (z.1, x)) (spatialDeriv G z) z.2 := by
  have h₀ := h.diff_jet 0 (by simpa using (zero_lt_one.trans_le hk)) z hz
  have hd := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp
    z.2 h₀
  have hd' : DifferentiableAt ℝ (fun x => G (z.1, x)) z.2 := by
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using hd
  exact hd'.hasFDerivAt

theorem SpatialRegular.hasFDerivAt_substitute (h : SpatialRegular k U G) (hk : 1 ≤ k)
    (hU : IsOpen U) {a b : ℝ} {p : C(Icc a b, E)} (hp : p ∈ pathDomain a b U) :
    HasFDerivAt (substitute a b G) (coefficientMap (substitute a b (spatialDeriv G) p)) p :=
  Parabolic.hasFDerivAt_substitute hU h.cont (h.continuous_deriv hk) (h.hasFDerivAt hk) hp

theorem SpatialRegular.fderiv_substitute_apply (h : SpatialRegular k U G) (hk : 1 ≤ k)
    (hU : IsOpen U) {a b : ℝ} {p : C(Icc a b, E)} (hp : p ∈ pathDomain a b U)
    (v : C(Icc a b, E)) (t : Icc a b) :
    fderiv ℝ (substitute a b G) p v t = spatialDeriv G (t, p t) (v t) := by
  rw [(h.hasFDerivAt_substitute hk hU hp).fderiv, coefficientMap_apply,
    substitute_apply (h.continuous_deriv hk) hp]

end Curvature.Parabolic
