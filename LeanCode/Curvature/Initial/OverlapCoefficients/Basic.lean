import Curvature.Initial.SpatialRemainders.Test
import Curvature.Initial.RotationCharts
import Curvature.Parabolic.Graph.CoefficientMap.Exterior

/-!
# The shell coefficients in Cartesian and rotation variables

For Lemma 72.19, use the same height and slope variables as in the
spatial remainder test. The differential of the metric is taken in
physical coordinates after rotating both tensor slots.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Parabolic.Graph (Field Ambient Plane point pointMap gamma B)
open Parabolic.Graph
open RicciCoordinates (Mat grad form)
open SpatialRemainders (Source)
open Local (rotate)
open Local.Rotation (Index)
open RotationCharts (Q)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

def position (z : Source) := point z.1.2 (z.1.1 + z.2.1)

def A (g : Field) (z : Source) := (gamma (g (position z)) z.2.2)⁻¹

def F (g k : Field) (z : Source) :=
  B (g (position z)) (grad g (position z)) (k (position z)) z.2.2 - 1

def A₀ (p : Plane) := (1 + Coefficient.square p)⁻¹

def F₀ (p : Plane) := √(1 + ‖p‖^2) - 1

abbrev Domain := Source × Plane

def chartA (g : Field) (i : Index) (z : Domain) :=
  A (rotate (Q i z.2) g) z.1

def chartF (g k : Field) (i : Index) (z : Domain) :=
  F (rotate (Q i z.2) g) (rotate (Q i z.2) k) z.1

def positionL : Source →L[ℝ] Ambient :=
  pointMap ∘L ((ContinuousLinearMap.snd ℝ ℝ Plane ∘L ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ ℝ Plane ∘L ContinuousLinearMap.fst ℝ _ _) +
      (ContinuousLinearMap.fst ℝ ℝ Plane ∘L ContinuousLinearMap.snd ℝ _ _)))

def slopeL : Source →L[ℝ] Plane :=
  ContinuousLinearMap.snd ℝ ℝ Plane ∘L ContinuousLinearMap.snd ℝ _ _

theorem positionL_apply (z : Source) : positionL z = position z := rfl

abbrev State := Mat 3 × (Ambient →L[ℝ] Mat 3) × Mat 3 × Plane

def slot : Coefficient.Slot → State →L[ℝ] Mat 3
  | .inl i => ContinuousLinearMap.apply ℝ (Mat 3) (RicciCoordinates.axis i) ∘L
      (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)
  | .inr 0 => ContinuousLinearMap.fst ℝ _ _
  | .inr 1 => ContinuousLinearMap.fst ℝ _ _ ∘L
      (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)

def pack : State →L[ℝ] Coefficient.Input :=
  LinearMap.toContinuousLinearMap {
    toFun s := WithLp.toLp 1 (WithLp.toLp 1
      (fun i => Coefficient.project 3 (slot i s)),s.2.2.2)
    map_add' a b := by
      change WithLp.toLp 1 (_,_) = WithLp.toLp 1 (_, _)
      congr 2
      exact congrArg (WithLp.toLp 1) (funext fun i => by simp)
    map_smul' c a := by
      change WithLp.toLp 1 (_,_) = WithLp.toLp 1 (_, _)
      congr 2
      exact congrArg (WithLp.toLp 1) (funext fun i => by simp) }

def state (g k : Field) (z : Source) : State :=
  (g (position z),fderiv ℝ g (position z),k (position z),z.2.2)

def flat (p : Plane) : State := (1,0,0,p)

def aMap (s : Coefficient.Input) := (Coefficient.gram s)⁻¹

def fMap (s : Coefficient.Input) :=
  B (Coefficient.G s) (Coefficient.D s) (Coefficient.K s) (Coefficient.P s) - 1

theorem smooth_aMap : ContDiffOn ℝ ∞ aMap Coefficient.V :=
  Coefficient.open_V.contDiffOn_iff.mpr fun _ hz =>
    Coefficient.inv_smooth Coefficient.gram_smooth.contDiffAt hz.2.1

theorem smooth_fMap : ContDiffOn ℝ ∞ fMap Coefficient.V :=
  Coefficient.open_V.contDiffOn_iff.mpr fun _ hz =>
    (Coefficient.B_smooth hz).sub contDiffAt_const

theorem G_pack {s : State} (h : s.1.IsSymm) : Coefficient.G (pack s) = s.1 :=
  Coefficient.project_eq h

theorem K_pack {s : State} (h : s.2.2.1.IsSymm) : Coefficient.K (pack s) = s.2.2.1 :=
  Coefficient.project_eq h

theorem P_pack (s : State) : Coefficient.P (pack s) = s.2.2.2 := rfl

theorem D_pack {s : State} (h : ∀ i, (s.2.1 (RicciCoordinates.axis i)).IsSymm) :
    Coefficient.D (pack s) = fun i => s.2.1 (RicciCoordinates.axis i) :=
  funext fun i => Coefficient.project_eq (h i)

theorem aMap_flat (p : Plane) : aMap (pack (flat p)) = A₀ p := by
  rw [aMap,Coefficient.gram,G_pack (s := flat p) Matrix.isSymm_one,P_pack]
  exact congrArg (·⁻¹) (Coefficient.gamma_one p)

theorem fMap_flat (p : Plane) : fMap (pack (flat p)) = F₀ p := by
  rw [fMap,G_pack (s := flat p) Matrix.isSymm_one,K_pack (s := flat p) Matrix.isSymm_zero,
    D_pack (s := flat p) (fun _ => Matrix.isSymm_zero),P_pack]
  exact congrArg (· - 1) (Coefficient.B_one p)

variable {g k : Field}

theorem smooth_state (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (state g k) :=
  (hg.comp positionL.contDiff).prodMk (((hg.fderiv_right (by simp)).comp
    positionL.contDiff).prodMk ((hk.comp positionL.contDiff).prodMk slopeL.contDiff))

theorem aMap_state (hp : ∀ x, (g x).PosDef) (k : Field) (z : Source) :
    aMap (pack (state g k z)) = A g z := by
  rw [aMap,Coefficient.gram,G_pack (s := state g k z)
    (Matrix.isHermitian_iff_isSymm.mp (hp _).isHermitian)]
  rfl

theorem fMap_state (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
    (hs : ∀ x, (k x).IsSymm) (z : Source) :
    fMap (pack (state g k z)) = F g k z := by
  have hh (x) := Matrix.isHermitian_iff_isSymm.mp (hp x).isHermitian
  rw [fMap,G_pack (s := state g k z) (hh _),K_pack (s := state g k z) (hs _),
    D_pack (s := state g k z) (fun i => RicciCoordinates.part_symm isOpen_univ
      (hg.differentiable (by simp) _) (fun y _ => hh y) (mem_univ _) i)]
  rfl

theorem state_mem (hp : ∀ x, (g x).PosDef) (k : Field) (z : Source) :
    pack (state g k z) ∈ Coefficient.V := by
  apply Coefficient.mem_of_positive
  rw [G_pack (s := state g k z) (Matrix.isHermitian_iff_isSymm.mp (hp _).isHermitian)]
  exact hp _

theorem smooth_A (g : Field) (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) :
    ContDiff ℝ ∞ (A g) := by
  rw [← funext (aMap_state hp g)]
  exact contDiffOn_univ.mp (smooth_aMap.comp (pack.contDiff.comp
    (smooth_state hg hg)).contDiffOn (fun x _ => state_mem hp g x))

theorem smooth_F (g k : Field) (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    (hp : ∀ x, (g x).PosDef) (hs : ∀ x, (k x).IsSymm) : ContDiff ℝ ∞ (F g k) := by
  rw [← funext (fMap_state hg hp hs)]
  exact contDiffOn_univ.mp (smooth_fMap.comp (pack.contDiff.comp
    (smooth_state hg hk)).contDiffOn (fun x _ => state_mem hp k x))

end Curvature.Initial.OverlapCoefficients
