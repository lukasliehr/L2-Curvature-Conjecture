import Curvature.Extension.Classical.Coupled
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Local classical realization of the linearized constraints

For `st:classical-extension:low-properties` and
`st:classical-extension:annulus-higher`, identify the global weak
derivatives only on the open region on which smooth data are given.
-/

open Filter MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Extension.Classical

open Weighted

private def coord (i j : Spatial) : Matrix3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := A i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

variable {Ω : Region} {z : Correction} {V U : X → Matrix3}

private theorem first_eq (hU : matrixField z.val.snd.repr =ᵐ[vol Ω] U)
    (hu : ContDiffOn ℝ ∞ U Ω) (i j k : Spatial) :
    derivative ⊤ (Weighted.multiplicity ![i]) (fun x => matrixField z.val.snd.repr x j k)
      =ᵐ[vol Ω] Radial.partial₁ i (fun x => U x j k) := by
  have hw := (ordered_weak (z.val.snd.mem.map (entry j k)).1 le_rfl ![i]).restrict
    (le_top : Ω ≤ ⊤)
  have hc : ContDiffOn ℝ (↑(1 : ℕ) : ℕ∞ω) (fun x => U x j k) Ω :=
    (coord j k).contDiff.comp_contDiffOn (hu.of_le (by simp))
  have hd := Sobolev.directional_weak (μ := volume) (m := 1) hc
    (vs := [Radial.basisVector i]) le_rfl
  rw [show Weighted.directions ![i] = [Radial.basisVector i] by
    simp [Weighted.directions, List.ofFn_succ, Radial.basisVector]] at hw
  exact hw.eq_of_source hd (hU.fun_comp (coord j k))

private theorem second_eq (hV : matrixField z.val.fst.repr =ᵐ[vol Ω] V)
    (hv : ContDiffOn ℝ ∞ V Ω) (i j k l : Spatial) :
    derivative ⊤ (Weighted.multiplicity ![i,j]) (fun x => matrixField z.val.fst.repr x k l)
      =ᵐ[vol Ω] Radial.partial₂ i j (fun x => V x k l) := by
  have hw := (ordered_weak (z.val.fst.mem.map (entry k l)).1 le_rfl ![i,j]).restrict
    (le_top : Ω ≤ ⊤)
  have hc : ContDiffOn ℝ (↑(2 : ℕ) : ℕ∞ω) (fun x => V x k l) Ω :=
    (coord k l).contDiff.comp_contDiffOn (hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have hd := Sobolev.directional_weak (μ := volume) (m := 2) hc
    (vs := [Radial.basisVector i, Radial.basisVector j]) le_rfl
  rw [show Weighted.directions ![i,j] = [Radial.basisVector i, Radial.basisVector j] by
    simp [Weighted.directions, List.ofFn_succ, Radial.basisVector]] at hw
  exact hw.eq_of_source hd (hV.fun_comp (coord k l))

theorem L0Raw_agrees (hV : matrixField z.val.fst.repr =ᵐ[vol Ω] V)
    (hU : matrixField z.val.snd.repr =ᵐ[vol Ω] U) (hv : ContDiffOn ℝ ∞ V Ω)
    (hu : ContDiffOn ℝ ∞ U Ω) : L0Raw z =ᵐ[vol Ω] localLinear V U := by
  have h₁ := first_eq hU hu
  have h₂ := second_eq hV hv
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₁ i j)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      ae_all_iff.mpr (h₂ i j k))] with x hx hy
  simp only [L0Raw, Radial.L, Radial.D, localLinear, hx, hy]

end Curvature.Extension.Classical
