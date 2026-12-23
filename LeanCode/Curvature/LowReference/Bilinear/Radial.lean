import Curvature.LowReference.Forcing.Source
import Curvature.LowReference.Prefix.ScreensFaces
import Curvature.ProductSlab.Completed.LevelVolume
import Curvature.Recovery.Datum.SignedCoarea

/-!
# Signed radial data on a framed product and the projected contraction

For `st:fd180-2:bilinear` and `st:fd180-2:regional`. The radial data of
`st:fm178-1:signed-data` are taken on the wave product of a geometry, where the representation of
the potential supplies them. The volume of that product is `dV`, its frame derivatives are the ones
of the framed product, and the levels of the phases are the faces of the bootstrap norms. So the
coarea estimate `st:fm178-1:signed-coarea` holds for the derivatives `e_a U` in the labels, with the
components of `N_σ = ∇u_σ/|∇u_σ|`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Bel (ChartPoint)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ}

/-- The component `(N_σ)_a = e_a u_σ / |∇u_σ|` of the unit gradient in the spatial frame. -/
def PhasePair.unitEntry {B : Framed S} (Q : PhasePair B) (σ : Sign) (θ : Sphere) (a : Fin 3)
    (z : ChartPoint) : ℝ := (Q.slope σ θ z)⁻¹ * B.ds (Q.phase σ θ) a z

namespace Geometry

variable (G : Geometry S d)

/-- The two phases on the wave product. -/
def radialPhases : Recovery.SignedPhases A (G.labelled.metric G.labelled.full)
    (cutClock G.labelled.full.J) where
  u σ z := G.labelled.phi G.labelled.full σ z.2 z.1
  smooth σ := G.phases.joint_smooth σ
  positive σ θ p := (G.labelled.phase G.labelled.full σ θ).slope_pos p

/-- Radial data of Definition `st:fm178-1:signed-data` on `I = [0,S]` for a scalar U in the labels,
in the form in which the completed representation supplies them. -/
abbrev RadialData (U : ChartPoint → ℝ) :=
  Recovery.SignedData G.radialPhases (G.labelled.vol G.labelled.full)
    (fun i q => (G.labelled.setting G.labelled.full).e i.succ q) (Icc 0 S) (Icc 0 S) (U ∘ incl)

/-- The faces of the phases satisfy the coarea formula of the wave product. -/
def radialLevels : G.radialPhases.LevelMeasures (G.labelled.vol G.labelled.full) where
  face σ θ v := (G.labelled.phase G.labelled.full σ θ).face v
  level σ θ v := (G.labelled.phase G.labelled.full σ θ).face_level v
  coarea σ θ f hf := by
    have D := G.labelled.vol_disintegration G.labelled.full σ θ
    let φ : ℝ → ℝ≥0∞ := fun s => ∫⁻ q : Coarea.Sheet (G.labelled.w G.labelled.full σ θ) s,
      f q.val * ENNReal.ofReal ((G.labelled.null G.labelled.full σ θ).b q.val)
        ∂(G.labelled.null G.labelled.full σ θ).nuL s
    have h₁ : ∫⁻ s, φ s = ∫⁻ v, φ (-σ.val * v) := by
      rcases σ.property with hσ | hσ
      · simp only [hσ,neg_neg,one_mul]
      · simp only [hσ,neg_mul,one_mul]
        exact (lintegral_neg_eq_self φ).symm
    refine (D.disintegrate f hf).trans (h₁.trans (lintegral_congr fun v => ?_))
    refine (lintegral_map (hf.mul D.measurable.ennreal_ofReal) measurable_subtype_coe).symm.trans ?_
    exact lintegral_congr fun p => congrArg (fun r => f p * ENNReal.ofReal r)
      ((G.labelled.phase G.labelled.full σ θ).null_b p)

/-- The levels are the faces of the pair of phases. -/
theorem radialLevels_face (σ : Sign) (θ : Sphere) (v : ℝ) :
    (G.radialLevels.face σ θ v).map (G.labelled.into G.labelled.full) = G.phases.face σ θ v :=
  G.level_measure σ θ v

/-- The slope of a phase on the wave product. -/
theorem radialPhases_b (σ : Sign) (θ : Sphere) (q : G.labelled.full.J × Space) :
    G.radialPhases.b σ q θ = (G.phases.slope σ θ (incl q))⁻¹ := by
  have hz : incl q ∈ slab S := incl_mem_slab (B := G.toFramed) q
  have h₁ := (G.labelled.phase G.labelled.full σ θ).signed q
  have h₂ : mvfderiv A (G.labelled.phi G.labelled.full σ θ) q
      (normal A (G.labelled.metric G.labelled.full) (cutClock G.labelled.full.J) q) =
      G.dT (G.phases.phase σ θ) (incl q) := by
    rw [← (G.labelled.setting G.labelled.full).first q]
    exact congrFun (G.labelled_T (G.phases.phase_smooth σ θ)) q
  have h₃ : G.dT (G.phases.phase σ θ) (incl q) = -σ.val * G.phases.slope σ θ (incl q) :=
    (time_rate G.toFramed hz (G.phases.phase_diff σ θ hz)).trans (G.phases.rate_eq σ θ hz)
  have hσ : σ.val * σ.val = 1 := Dispersive.Rays.TransportedDatum.sign_sq σ
  have h₄ := h₁.symm.trans (h₂.trans h₃)
  refine congrArg Inv.inv ?_
  have h₅ := congrArg (fun x => -σ.val * x) h₄
  simp only [← mul_assoc,neg_mul_neg,hσ,one_mul] at h₅
  exact h₅

/-- The component of the phase derivative along a frame vector. -/
theorem radialPhases_component (σ : Sign) (θ : Sphere) (i : Fin 3)
    (q : G.labelled.full.J × Space) :
    G.radialPhases.component σ q θ ((G.labelled.setting G.labelled.full).e i.succ q) =
      G.ds (G.phases.phase σ θ) i (incl q) :=
  (G.radialPhases.component_eq (G.labelled.slab G.labelled.full) σ θ
    ((G.labelled.setting G.labelled.full).e_clock i q)).trans
      (congrFun (G.labelled_d (G.phases.phase_smooth σ θ) i) q)

/-- The normal contraction of three fields in the labels. -/
theorem radialPhases_normal (V : Fin 3 → ChartPoint → ℝ) (σ : Sign) (θ : Sphere)
    (q : G.labelled.full.J × Space) :
    G.radialPhases.normalPart (fun i q => (G.labelled.setting G.labelled.full).e i.succ q)
      (fun a => V a ∘ incl) σ θ q =
        ∑ a, G.phases.unitEntry σ θ a (incl q) * V a (incl q) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb := (G.radialPhases.b_pos σ q θ).ne'
  have h := G.radialPhases_component σ θ i q
  rw [Recovery.SignedPhases.component] at h
  have h' := congrArg (G.radialPhases.b σ q θ * ·) h
  simp only [← mul_assoc,mul_inv_cancel₀ hb,one_mul] at h'
  rw [smul_eq_mul,h',G.radialPhases_b]
  rfl

end Geometry
end Curvature.Strategy.Provisional
