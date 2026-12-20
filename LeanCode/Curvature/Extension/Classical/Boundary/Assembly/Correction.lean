import Curvature.Extension.Classical.Interior.Representatives

/-!
# Smooth pointwise corrections in the trace-free subspace

An almost everywhere trace constraint on a smooth array fixes its
orthogonal projection everywhere. This produces the pointwise field
used for the exterior estimates.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Interior Weighted

variable {V U : X → Sym} {z : Correction} {v v' : X → CorrectionValue}

def correctionField (V U : X → Sym) (x : X) : CorrectionValue :=
  WithLp.toLp 2 (V x, Sym0.orthogonalProjectionOnto (U x).val)

theorem correctionField_smooth (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (correctionField V U) :=
  WithLp.contDiff_toLp.comp (hV.prodMk
    (Sym0.orthogonalProjectionOnto.contDiff.comp (Sym.subtypeL.contDiff.comp hU)))

theorem correctionField_first (V U : X → Sym) : Interior.first (correctionField V U) = V := rfl

theorem correctionField_second (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    (hu : U =ᵐ[volume] z.val.snd.repr) : second (correctionField V U) = U := by
  have hc : Continuous (second (correctionField V U)) :=
    secondL.continuous.comp (correctionField_smooth hV hU).continuous
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hc hU.continuous
  have hg := z.trace_free.filter_mono
    (ae_mono (show (volume : Measure X) ≤ vol ⊤ by rw [vol_top]))
  filter_upwards [hu, hg] with x hx hh
  have hv : (U x).val ∈ Sym0 := hx.symm ▸ hh
  apply Subtype.ext
  exact congrArg (fun u : Sym0 => u.val)
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨(U x).val, hv⟩ : Sym0))

theorem correction_unique (hv : ContDiff ℝ ∞ v) (hv' : ContDiff ℝ ∞ v')
    (hr : Represents z v) (hr' : Represents z v') : v = v' := by
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hv.continuous hv'.continuous
  filter_upwards [hr.1.symm.trans hr'.1, hr.2.symm.trans hr'.2] with x hx hy
  apply (WithLp.equiv 2 (Sym × Sym0)).injective
  exact Prod.ext hx (Subtype.ext (congrArg (fun u : Sym => u.val) hy))

end Curvature.Extension.Classical.Boundary
