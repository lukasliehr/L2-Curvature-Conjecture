import Curvature.Regional.Norms.Basic

/-!
# Measurability of actual traces

For `st:global-maximal:regional-norms`, continuity is tested on D in
the given smooth global frame. The tensor can be extended by zero
outside D, with no regularity imposed on that extension.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration
open Angular (Sphere)
local notation "A" => 𝓡∂ 4

variable {terminal : Bool} {R : UnitSlab terminal} {m : ℕ} {D : Set R.M}

def ContinuousFieldOn (R : UnitSlab terminal) (W : Field R m) (D : Set R.M) : Prop :=
  ∀ j : Fin m → Slot, ContinuousOn
    (fun p => Tensor.components (R.C.frame p) 0 m (W p) (Fin.elim0,j)) D

theorem ContinuousFieldOn.norm {W : Field R m} (hw : ContinuousFieldOn R W D) :
    ContinuousOn (length R W) D := by
  simp_rw [show length R W = _ from funext (length_eq W)]
  exact (continuousOn_finsetSum _ (fun j _ => (hw j).pow 2)).sqrt

theorem continuous_L_coord (P : UnitPhase R) (θ : Sphere) (i : Slot) :
    Continuous (fun p => (R.C.frame p).dualBasis i (P.L θ p)) := by
  have hd : Continuous (fun p => Connection.D A (R.C.e i) (P.u θ) p) :=
    (P.frame_derivative i).mdifferentiable.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hb : Continuous (P.b θ) := P.smooth_b.continuous.comp
    (continuous_const.prodMk continuous_id)
  apply ((continuous_const (y := Connection.sign i)).mul (hb.mul hd)).congr
  intro p
  rw [Basis.dualBasis_apply,R.C.coord]
  simp only [Pi.mul_apply,Connection.D,P.differential,mul_inv_cancel_left₀ (P.positive θ p).ne']

theorem ContinuousFieldOn.insert {W : Field R (m+1)} (hw : ContinuousFieldOn R W D)
    (P : UnitPhase R) (θ : Sphere) : ContinuousFieldOn R (inserted R W (P.L θ)) D := by
  intro j
  simp only [inserted,Tensor.insert_first]
  exact continuousOn_finsetSum _ (fun i _ =>
    (continuous_L_coord P θ i).continuousOn.mul (hw (Fin.cons i j)))

theorem ContinuousFieldOn.slice {W : Field R (m+1)} (hw : ContinuousFieldOn R W D) (s : R.J) :
    ContinuousOn (length R W ∘ R.j s) (R.j s ⁻¹' D) :=
  hw.norm.comp continuous_subtype_val.continuousOn (mapsTo_preimage _ _)

theorem ContinuousFieldOn.face {W : Field R (m+1)} (hw : ContinuousFieldOn R W D)
    (P : UnitPhase R) (θ : Sphere) (v : ℝ) :
    ContinuousOn (fun q : P.face θ v => faceLength P W θ q.val) (Subtype.val ⁻¹' D) :=
  (hw.insert P θ).norm.comp continuous_subtype_val.continuousOn (mapsTo_preimage _ _)

theorem trace_measurable {W : Field R (m+1)} (hw : ContinuousFieldOn R W D)
    (hd : MeasurableSet D) (s : R.J) (P : UnitPhase R) (θ : Sphere) (v : ℝ) :
    MeasurableSet (R.j s ⁻¹' D) ∧ MeasurableSet ((Subtype.val : P.face θ v → R.M) ⁻¹' D) ∧
    Measurable ((R.j s ⁻¹' D).restrict (length R W ∘ R.j s)) ∧
    Measurable (((Subtype.val : P.face θ v → R.M) ⁻¹' D).restrict
      (fun q => faceLength P W θ q.val)) :=
  ⟨hd.preimage measurable_subtype_coe,hd.preimage measurable_subtype_coe,
    (hw.slice s).restrict.measurable,(hw.face P θ v).restrict.measurable⟩

end Curvature.Regional
