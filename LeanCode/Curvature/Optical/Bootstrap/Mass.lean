import Curvature.Optical.Bootstrap.Mass.Time

/-!
# Weak mass transport in the full parallel list

For `st:fd112-2:mass-row`, take the ambient projected section
derivative in the ordered pair of lifted parallel columns. The
first slot differentiates. The two distributional replacements
use uniqueness on the open slab. They require no derivatives of
the source errors or cap values of the potentials.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Bootstrap.SmallFace

open Sharp (X Cutoff slab openSlab)
open Sharp.Frame (ListSpace)
open Angular (Space)
open Heat (Profiles)
open Sobolev (HasWeakDeriv hasWeakDeriv_of_contDiffOn)
open Hodge.Geometry (inside)
open NormalFoliation
open scoped Classical

variable {s h η K₀ : ℝ} {C : Cutoff} {p : Profiles}
    (A : SmallFace C p K₀ h η s) {z : PlaneEvent}

local notation "S" => 𝓘(ℝ,ℝ × Space)
local notation "U" => openSlab s
local notation "b₀" => finBasis ℝ (ℝ × Space)
local notation "f" => A.B.d.interior


set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def weightedRho (z : PlaneEvent) := if hz : z ∈ U then
  A.setting.n z * (f).rho (A.setting.point z hz.1) else 0

def weightedGradient (z : PlaneEvent) : ListSpace 2 := if hz : z ∈ U then
  let q := A.setting.point z hz.1
  letI := tangent_finite S q
  let e := (A.setting.e z.1 z.2).map (A.setting.openLift z hz.1)
  WithLp.toLp 2 fun w =>
    bilinear ((f).weightedTorsion b₀ q) (e (w 0)) (e (w 1))
  else 0

def shearPair (z : PlaneEvent) (M : ListSpace 2) :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    bilinear (A.H z) (A.setting.e z.1 z.2 i) (A.setting.e z.1 z.2 j) * M ![i,j]

theorem weighted_pair (hz : z ∈ U) :
    A.shearPair z (A.weightedGradient z) =
      (f).screen.pair (f).chiHat ((f).weightedTorsion b₀) (A.setting.point z hz.1) := by
  letI := tangent_finite S (A.setting.point z hz.1)
  have he := A.setting.openLift_ortho hz.1 (A.setting.ortho (inside hz.1))
  rw [shearPair,weightedGradient,dif_pos hz,(f).screen.pair_sum (A.setting.point_domain hz.1) he]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine congrArg₂ (· * ·) ?_ rfl
  simp only [Basis.map_apply]
  exact (A.setting.h_open hz.1 (A.setting.e z.1 z.2 i) (A.setting.e z.1 z.2 j)).symm

/-- All remaining contractions are intrinsic screen pairings at the
same lifted point. In particular `lapseTorsion` is d_P n ⊗ ζ and
the quadratic scalar uses v = d_P log n. -/
def massRhs (R : PlaneEvent → ℝ) (M : PlaneEvent → ListSpace 2) (z : PlaneEvent) : ℝ :=
  if hz : z ∈ U then
    let q := A.setting.point z hz.1
    let n := A.setting.n z
    let t := A.tau z
    (-n * t * A.mass z) + 2*n*(f).screen.pair ((f).zetaBar - (f).zeta) ((f).screen.dP (f).tau) q -
      4*A.shearPair z (M z) - 2*t*(R z) +
      4*(f).screen.pair (f).chiHat (f).lapseTorsion q -
      4*n*(f).screen.pair (f).chiHat (f).torsionSquare q +
      n*(f).tauBar q*(f).screenNorm (f).chiHat q^2 +
      n*t*(f).screen.pair (f).chiHat (f).chiBarHat q -
      n * t * (f).quadratic q
  else 0

theorem mass_point (hz : z ∈ U) :
    fderiv ℝ A.mass z (1,0) = A.massRhs A.weightedRho A.weightedGradient z := by
  rw [(A.mass_regular hz).2,massRhs,dif_pos hz,weightedRho,dif_pos hz]
  dsimp only
  rw [A.weighted_pair hz,A.mass_at hz,show A.tau z = (f).tau (A.setting.point z hz.1) from
    (A.setting.tau_open hz.1).symm]
  exact (f).weighted_mass b₀ (A.setting.point_domain hz.1)

theorem mass_weak :
    Hodge.WeakTime s A.mass (A.massRhs A.weightedRho A.weightedGradient) := by
  letI : (volume : Measure PlaneEvent).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hs : ContDiffOn ℝ 1 A.mass U :=
    fun z hz => ((A.mass_regular hz).1.of_le (by simp)).contDiffWithinAt
  exact HasWeakDeriv.congr (hasWeakDeriv_of_contDiffOn hs (1,0)) EventuallyEq.rfl
    ((ae_restrict_mem (openSlab s).isOpen.measurableSet).mono fun _ hz => A.mass_point hz)

theorem mass_row {W D E : PlaneEvent → ℝ} {P Y G : PlaneEvent → ListSpace 2}
    (hW : Hodge.WeakTime s W D) (hP : Hodge.WeakTime s P Y)
    (hR : Hodge.WeakTime s W (A.weightedRho - E))
    (hG : Hodge.WeakTime s P (A.weightedGradient - G)) :
    Hodge.WeakTime s A.mass (A.massRhs (D+E) (Y+G)) := by
  refine HasWeakDeriv.congr A.mass_weak EventuallyEq.rfl ?_
  filter_upwards [HasWeakDeriv.unique hW hR,HasWeakDeriv.unique hP hG] with q hq hq'
  have he : (D+E) q = A.weightedRho q := by rw [Pi.add_apply,hq,Pi.sub_apply,sub_add_cancel]
  have he' : (Y+G) q = A.weightedGradient q := by rw [Pi.add_apply,hq',Pi.sub_apply,sub_add_cancel]
  simp only [massRhs,he,he']

end Curvature.Optical.Bootstrap.SmallFace
