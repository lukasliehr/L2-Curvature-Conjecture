import Curvature.Initial.ForcedStrip
import Curvature.Initial.GraphMeasures.Volume
import Curvature.Initial.Continuity.GeometricRotation.Volume

/-!
# The lapse and area factors in rotated graph coordinates

For `st:fm062-1:strip-volume`, identify the spatial differential
by differentiating the inverse identity within the closed
cylinder. Only positive speed is used. There is no smallness
condition on the phase or on the tilt for the volume formula.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Volume
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label Φ q slope W W_pos N form_N form_N_self)
open RicciCoordinates (form)
open Continuity (times box box_mono box_unique direction)
open Local (rotate)

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase}
    (h : Datum T CL ε g k F) (w : Sphere) {z : Label}

theorem rho_eq (F : Phase) (g : Field) (hz : z ∈ box 2) :
    F.rho g w z.1 z.2 = Continuity.rho (rotate (F.Q w) g) (F.f w) z := by
  rw [Phase.rho,EntireGraph.rho,EntireGraph.induced,← F.slope_eq w hz.1]
  rfl

theorem chart_density {f dt : Label → ℝ} (hg : ∀ x, (g x).PosDef) (z : Label) :
    Continuity.a g f dt z * Continuity.rho g f z = dt z * √(g (Φ f z)).det := by
  have hw := (W_pos (hg (Φ f z)) (slope f z))
  rw [Continuity.rho,Parabolic.Graph.metric,GraphMeasures.det_gamma (hg _),
    Real.sqrt_mul (hg _).det_pos.le,Real.sqrt_sq hw.le,Continuity.a,Parabolic.Graph.weight]
  field_simp

include h

theorem rotated_positive (x : Ambient) : (rotate (F.Q w) g x).PosDef :=
  Local.rotate_positive (F.orthogonal w) h.ambient.data.positive x

theorem du_rotated (hz : z ∈ box 2) (v : Ambient) :
    F.du w (F.X w z) (euclideanOperator (F.Q w) v) =
      (F.dt w z)⁻¹ * ⟪q (slope (F.f w) z),v⟫ := by
  let L := euclideanOperator (F.Q w)
  let d := fderivWithin ℝ (Φ (F.f w)) (box (F.pre w).cap) z
  have hd := ((F.pre w).graph_smooth.differentiableOn (by simp) z
    (box_mono (F.pre w).le_cap hz)).hasFDerivWithinAt
  have hX : HasFDerivWithinAt (F.X w) (L.comp d) (box 2) z :=
    L.hasFDerivAt.comp_hasFDerivWithinAt z (hd.mono (box_mono (F.pre w).le_cap))
  have hu := ((h.inverse.smooth_u w).differentiableOn (by simp) _ (F.mem w hz)).hasFDerivWithinAt
  have he : HasFDerivWithinAt (fun y : Label => y.1)
      ((F.du w (F.X w z)).comp (L.comp d)) (box 2) z :=
    (hu.comp z hX (fun _ hy => F.mem w hy)).congr (fun _ hy => (F.u_X w hy).symm)
      (F.u_X w hz).symm
  have hd' := he.fderivWithin (box_unique (by norm_num : (-2:ℝ) < 2) z hz)
  rw [(hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin
    (box_unique (by norm_num : (-2:ℝ) < 2) z hz))] at hd'
  have hv := DFunLike.congr_fun hd'.symm (direction (F.f w) (F.dt w) z v)
  change F.du w (F.X w z) (L (d (direction (F.f w) (F.dt w) z v))) = _ at hv
  have hm : d (direction (F.f w) (F.dt w) z v) = v := (F.pre w).inverse_direction hz v
  rw [hm] at hv
  exact hv

theorem gradient_rotated (hz : z ∈ box 2) :
    F.gradient g w (F.X w z) =
      (Continuity.a (rotate (F.Q w) g) (F.f w) (F.dt w) z)⁻¹ •
        euclideanOperator (F.Q w)
          (Parabolic.Graph.normal (rotate (F.Q w) g) (F.f w) z) := by
  let G := rotate (F.Q w) g (Φ (F.f w) z)
  let p := slope (F.f w) z
  let L := euclideanOperator (F.Q w)
  have hg : G.PosDef := rotated_positive h w _
  have hw := (W_pos hg p).ne'
  let n := (F.dt w z / W G p)⁻¹ • L (N G p)
  have he : form (g (F.X w z)) n = F.du w (F.X w z) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨v,hv⟩ := (Local.iso (F.orthogonal w)).surjective v
    rw [← hv,Local.iso_apply,du_rotated h w hz]
    change form (g (F.X w z)) ((F.dt w z / W G p)⁻¹ • L (N G p)) (L v) =
      (F.dt w z)⁻¹ * ⟪q p,v⟫
    have hL : form (g (F.X w z)) (L (N G p)) (L v) = form G (N G p) v :=
      (Local.form_rotate (F.Q w) g (Φ (F.f w) z) (N G p) v).symm
    rw [map_smul,_root_.smul_apply,smul_eq_mul,hL]
    change (F.dt w z / W G p)⁻¹ * form G (N G p) v = _
    rw [form_N hg,inv_div,div_eq_mul_inv]
    field_simp
  have hi := RicciCoordinates.form_invertible (h.ambient.data.positive (F.X w z)).det_pos.ne'
  rw [Phase.gradient,← he,hi.inverse_apply_self]
  rfl

theorem lapse_rotated (hz : z ∈ box 2) :
    F.a g w (F.X w z) = Continuity.a (rotate (F.Q w) g) (F.f w) (F.dt w) z := by
  let a := Continuity.a (rotate (F.Q w) g) (F.f w) (F.dt w) z
  let n := Parabolic.Graph.normal (rotate (F.Q w) g) (F.f w) z
  let L := euclideanOperator (F.Q w)
  have ha : 0 < a := div_pos ((F.pre w).positive z hz) (W_pos (rotated_positive h w _) _)
  have he : form (g (F.X w z)) (L n) (L n) = 1 :=
    (Local.form_rotate (F.Q w) g (Φ (F.f w) z) n n).symm.trans
      (form_N_self (rotated_positive h w _) _)
  rw [Phase.a,gradient_rotated h w hz]
  change (√(form (g (F.X w z)) (a⁻¹ • L n) (a⁻¹ • L n)))⁻¹ = a
  rw [map_smul,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,he,mul_one,← sq,
    Real.sqrt_sq (inv_pos.mpr ha).le,inv_inv]

end Curvature.Initial.ForcedStrip.Volume
