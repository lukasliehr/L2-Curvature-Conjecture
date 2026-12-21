import Curvature.Initial.ForcedStrip
import Curvature.Initial.ForcedStrip.Measurable

/-!
# Angular variations and closure norms

Definition 49.7 (`st:initial-angular:variations`). All the arguments of
ambient tensors and the scalar germ in the varying Laplacian stay fixed.
The parabolic input uses pointwise suprema, while the closure quantities
below use essential suprema in the level parameter.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)

open Norms (stripLp stripSup timeLp timeSup leafH mixedH timeMeasure)

namespace Phase

variable (F : Phase) (w : Sphere) (g : Field) (d : Direction w)

def H₁ := F.variation w d (F.H g) 1
def H₂ := F.variation w d (F.H g) 2

def δtheta (i : ℕ) (x X Y : Ambient) :=
  F.variation w d (fun z y => F.theta g z y X Y) i x

def δshape (i : ℕ) (x X : Ambient) :=
  F.variation w d (fun z y => F.shape g z y X) i x

def δprojection (i : ℕ) (x X : Ambient) :=
  F.variation w d (fun z y => F.projection g z y X) i x

def δα := F.variation w d (F.alpha g)

def δp := F.variation w d (fun z => F.dP g z (F.a g z))

def C (i : ℕ) (φ : Ambient → ℝ) (x : Ambient) :=
  iteratedDeriv i (fun t => F.laplaceP g (d.arc t) φ x) 0

def A₁ :=
  mixedH F w ⊤ 1 (F.v w g d) + mixedH F w 2 2 (F.v w g d) +
  stripSup F w (F.v w g d) + mixedH F w 2 (1/2) (F.r w g d) +
  mixedH F w ⊤ (-1/2) (F.r w g d) + mixedH F w 2 (-3/2) (F.nScalar g w (F.r w g d))

def firstThetaSize := F.energy g w (F.T₁ w g d)

def M₁ := stripSup F w (fun x => Continuity.length (g x) (F.W w g d x))

def A₂ :=
  mixedH F w 2 (3/2) (F.secondLapse w g d) +
  mixedH F w ⊤ (1/2) (F.secondLapse w g d) +
  mixedH F w 2 (-1/2) (F.nScalar g w (F.secondLapse w g d))

def secondThetaSize := stripLp F g w 2 (F.tensorPLength g w (F.T₂ w g d))

def Z₂ := F.secondNormalSize w g d

end Phase

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}

theorem Norms.mixedH_top_le {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ) (b : ℝ) :
    mixedH F w ⊤ b φ ≤ timeSup (fun s => leafH F w s b φ) := by
  rw [mixedH,timeLp,if_pos (Measurable.scalar_ae hφ b),eLpNorm_exponent_top]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc
    (a := (-2:ℝ)) (b := 2))] with s hs
  simpa [timeSup] using (le_iSup₂_of_le s hs le_rfl :
    leafH F w s b φ ≤ timeSup (fun r => leafH F w r b φ))

theorem Datum.closure_finite (H : Datum T CL ε g k F) (d : Direction w) :
    F.A₁ w g d < ⊤ ∧ F.firstThetaSize w g d < ⊤ ∧ F.M₁ w g d < ⊤ ∧
    F.A₂ w g d < ⊤ ∧ F.secondThetaSize w g d < ⊤ ∧ F.Z₂ w g d < ⊤ := by
  have hn := H.finite.normal w d
  have h₂ := H.finite.secondLapse w d
  simp only [Phase.firstNormalSize,Phase.secondLapseSize,ENNReal.add_lt_top] at hn h₂
  refine ⟨lt_of_le_of_lt ?_ (H.finite.lapse w d),?_,hn.1.1.1.1.2,?_,h₂.2,
    H.finite.secondNormal w d⟩
  · exact add_le_add (add_le_add (add_le_add_left (add_le_add_left (add_le_add_left
      (Norms.mixedH_top_le (H.inverse.regular_v H.ambient d) 1) _) _) _)
      (Norms.mixedH_top_le (H.inverse.regular_r H.ambient d) _)) le_rfl
  · exact ENNReal.add_lt_top.mpr hn.1.1.1.1.1
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h₂.1.1.1,lt_of_le_of_lt
      (Norms.mixedH_top_le (H.inverse.regular_secondLapse H.ambient d) _) h₂.1.1.2⟩,h₂.1.2⟩

end Curvature.Initial.ForcedStrip
