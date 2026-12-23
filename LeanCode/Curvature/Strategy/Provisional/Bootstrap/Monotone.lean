import Curvature.Optical.Bootstrap.Sharp
import Curvature.Strategy.Provisional.Rows

/-!
# Monotonicity in the constants and in the rows

For `st:fd152-4:bootstrap`. The sharp bounds on a face stay true for a larger constant, so one
constant `C_s ≥ K_sh` serves for all conclusions. The third running row is the bulk part of the
energy of `χ`, a summand of the second row with the same measure, so two rows control the bootstrap.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Heat (Profiles)
open Joint (Grad)
open Sharp (Cutoff)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B L : ℝ} {A : SmallFace C p K₀ h η s}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

theorem FaceBounds.mono {Pχ Gχ : PlaneEvent → Grad 2} {Pζ Gζ : PlaneEvent → Grad 1}
    (H : FaceBounds A B Pχ Gχ Pζ Gζ) (h : B ≤ L) : FaceBounds A L Pχ Gχ Pζ Gζ := by
  have hle : ENNReal.ofReal (B*η) ≤ ENNReal.ofReal (L*η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h A.positive.le)
  obtain ⟨W,D,w₀,E,w,d,e,hg⟩ := H.pair
  exact ⟨H.size,H.flux,H.cap,⟨W,D,w₀,E,w,d,e,hg.mono h⟩,H.w,H.mass,H.chi,H.zeta,H.six.trans hle,
    H.chi_bound.trans hle,H.zeta_bound.trans hle⟩

/-- The sharp bounds and decompositions with a larger constant. -/
theorem Full.mono (H : Full A B) (h : B ≤ L) : Full A L := by
  obtain ⟨Pχ,Gχ,Pζ,Gζ,hb,hχ,hζ⟩ := H
  exact ⟨Pχ,Gχ,Pζ,Gζ,hb.mono h,hχ,hζ⟩

end Curvature.Optical.Bootstrap.SharpEstimate

namespace Curvature.Strategy.Provisional

open Angular (Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical.NormalData (Sign)

variable {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c r : ℝ)

/-- The first row of a face is at most the first running row. -/
theorem rayRow_le_runningRow : rayRow T σ θ c r ≤ runningRow T 0 r :=
  le_iSup₂_of_le σ θ (le_iSup (fun c => rayRow T σ θ c r) c)

/-- The third row is the bulk part of the energy of `χ` in the second row. -/
theorem shearRow_le_supremumRow : shearRow T σ θ c r ≤ supremumRow T σ θ c r := by
  have h₁ : shearRow T σ θ c r ≤ faceEnergy T σ θ c r (chiField T σ θ) :=
    le_self_add.trans le_self_add
  exact h₁.trans (le_self_add.trans (le_self_add.trans le_self_add))

/-- `X₃(r) ≤ X₂(r)` for all r, including zero. -/
theorem runningRow_third_le : runningRow T 2 r ≤ runningRow T 1 r :=
  iSup_mono fun σ => iSup_mono fun θ => iSup_mono fun c => shearRow_le_supremumRow T σ θ c r

end Curvature.Strategy.Provisional
