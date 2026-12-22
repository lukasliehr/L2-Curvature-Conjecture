import Curvature.Initial.HorizontalCalculus.Rows
import Curvature.Initial.HorizontalCalculus.Chart
import Curvature.Initial.HorizontalDerivatives.Projection

/-!
# Raising a tangent covector in the divergence estimate

Part (P3)(vi) in `st:fd062-2:products`. With fixed Cartesian
components the dual is obtained with the pulled-back inverse
metric, acting at the input order. Vanishing on the normal is
equivalent to tangency of the dual vector.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Leaf (CVec Tangent vectorPart RepresentsC pull SmoothRow)
open IncomingMultipliers (embed)

namespace Musical

def dual (g : Field) (v : CVec) : CVec :=
  fun i x => ∑ j, ((g x)⁻¹ i j : ℂ) * v j x

theorem dual_part (g : Field) (v : CVec) (x : Ambient) (L : ℂ →L[ℝ] ℝ) :
    vectorPart L (dual g v) x = euclideanOperator (g x)⁻¹ (vectorPart L v x) := by
  apply PiLp.ext
  intro i
  change L (∑ j, ((g x)⁻¹ i j : ℂ) * v j x) = ∑ j, (g x)⁻¹ i j * L (v j x)
  simp_rw [← Complex.real_smul,map_sum,map_smul,smul_eq_mul]

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)

include h

theorem tangent_iff (v : CVec) :
    Tangent F w s (dual g v) ↔ ∀ x ∈ F.P w s,
      ⟪F.N g w x,vectorPart Complex.re v x⟫_ℝ = 0 ∧
      ⟪F.N g w x,vectorPart Complex.im v x⟫_ℝ = 0 := by
  have he (x : Ambient) (hx : x ∈ F.P w s) (L : ℂ →L[ℝ] ℝ) :
      F.du w x (vectorPart L (dual g v) x) = 0 ↔
      ⟪F.N g w x,vectorPart L v x⟫_ℝ = 0 := by
    obtain ⟨⟨t,y⟩,hz,rfl⟩ := hx.1
    have hu := (F.u_X w hz).symm.trans hx.2
    dsimp only at hu
    subst t
    let x := F.X w (s,y)
    have h₁ := (HorizontalDerivatives.a_pos h y).ne'
    rw [dual_part,← mul_eq_zero_iff_left h₁,← ForcedStrip.S2.form_gradient h.metric,
      ← smul_eq_mul,← smul_apply,← map_smul,← Phase.N,
      Parabolic.Graph.form_inner,← euclideanOperator_mul,Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (h.metric _).det_pos.ne'),euclideanOperator_one]
  exact forall_congr' fun x => forall_congr' fun hx =>
    and_congr (he x hx Complex.reCLM) (he x hx Complex.imCLM)

theorem raise {b : ℝ} (hb : |b| ≤ 3/2) :
    ∃ T : Row (Fin 3) b →L[ℂ] Row (Fin 3) b,
      (∀ U, rowSize (T U) ≤ ENNReal.ofReal (3*C) * rowSize U) ∧
      ∀ v : CVec, SmoothRow F w s v → ∀ U : Row (Fin 3) b,
        RepresentsC F w s v U → RepresentsC F w s (dual g v) (T U) := by
  let A (i j : Fin 3) := embed fun y => (g (F.X w (s,y)))⁻¹ i j
  have ha (i j) : Mult (A i j) b C := Mult.of_coeff (h.upper i j) hb
  refine ⟨Rows.matrix ha,fun U => ?_,fun v hv U he i => ?_⟩
  · simpa only [Fintype.card_fin,Nat.cast_ofNat] using! Rows.matrix_bound ha U
  have hc : Charts (fun j => pull F w s (v j)) U := ⟨fun j => smooth_pull h (hv j),he⟩
  exact Rows.smooth (ha i) hc

end Musical

end Curvature.Initial.HorizontalCalculus
