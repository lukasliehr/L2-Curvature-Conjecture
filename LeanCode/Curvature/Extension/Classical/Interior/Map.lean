import Curvature.Extension.Classical.Interior.Basic
import Curvature.Extension.Classical.Residual.Smooth
import Curvature.Extension.Classical.Agreement.Linear
import Curvature.Extension.Classical.Agreement.Local

/-!
# Comparing the local and whole-space nonlinear residual

`st:classical-extension:annulus-higher`. When the correction has a smooth
representative, the weak and classical computations agree almost everywhere.
The metric itself agrees pointwise by continuity.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Extension.Classical.Interior

open Weighted
attribute [local instance] Residual.inputSpace Residual.correctionReal Residual.pairReal Residual.sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

variable {z : Correction} {v : X → CorrectionValue}

theorem first_smooth (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (first v) :=
  (WithLp.fstL 2 ℝ Sym Sym0).contDiff.comp hv

theorem second_smooth (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (second v) :=
  includeSym0.contDiff.comp ((WithLp.sndL 2 ℝ Sym Sym0).contDiff.comp hv)

theorem matrix_smooth {u : X → Sym} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (matrixField u) :=
  (LinearMap.toContinuousLinearMap entries.toLinearMap).contDiff.comp
    (Sym.subtypeL.contDiff.comp hu)

theorem local_metric_eq (hv : ContDiff ℝ ∞ v) (hr : Represents z v) :
    metric z 0 = metricValue v := by
  let y : Input := WithLp.toLp 1 (z,0)
  have he : Residual.h y = z.val.fst := by
    rw [Residual.h_apply]
    exact zero_add _
  have hx := z.val.fst.representative_unique (first_smooth hv).continuous hr.1.symm
  funext x
  change entries (metricField y.fst y.snd x).val = _
  rw [Residual.metricField_eq, he, hx, Residual.metric_entries_eq]
  rfl

theorem local_metric (hz : ‖z‖ < Residual.τ) (hv : ContDiff ℝ ∞ v) (hr : Represents z v) :
    ∀ x w : X, (1/2 : ℝ) * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (metricValue v x).mulVec w.ofLp := by
  have he := Residual.elliptic (Residual.correction_mem
    (show z ∈ ball (0 : Correction) Residual.τ by simpa [mem_ball]))
  rw [← local_metric_eq hv hr]
  exact fun x w => (he x w).1

theorem local_projection (hv : ContDiff ℝ ∞ v) (hr : Represents z v) :
    joinedK z 0 =ᵐ[volume] fun x => project (metricValue v x) (matrixField (second v) x) := by
  have h₀ : (0 : T Sym).repr =ᵐ[volume] 0 := Residual.on_volume Space.repr_zero
  filter_upwards [h₀,hr.2] with x hx hx'
  rw [joinedK, local_metric_eq hv hr]
  change project _ (entries ((0 : T Sym).repr x).val + entries (z.val.snd.repr x).val) = _
  rw [hx, Pi.zero_apply, hx']
  simp [matrixField]

theorem local_project_smooth {g k : X → Matrix3} (hg : ContDiff ℝ ∞ g)
    (hk : ContDiff ℝ ∞ k) (hp : Positive g univ) :
    ContDiffOn ℝ ∞ (fun x => project (g x) (k x)) ((⊤ : Region) : Set X) := by
  have hi := (Weighted.matrix_inverse (U := ((⊤ : Region) : Set X)) isOpen_univ (by simp : 1 ≤ (∞ : ℕ∞ω))
    hg.contDiffOn (fun x hx => (hp x hx).det_pos.ne')).1
  unfold project
  have he : ContDiffOn ℝ ∞ (fun x => ∑ i, ∑ j, (g x)⁻¹ i j * k x i j) ((⊤ : Region) : Set X) :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (coord_smooth hi i j).mul (coord_smooth hk.contDiffOn i j)
  exact hk.contDiffOn.sub (((contDiffOn_const (c := (1/3 : ℝ))).mul he).smul hg.contDiffOn)

theorem local_N (hz : ‖z‖ < Residual.τ) (hv : ContDiff ℝ ∞ v) (hr : Represents z v) :
    RepresentsY (Residual.N z) (nonlinear v) := by
  have hy := Residual.correction_mem
    (show z ∈ ball (0 : Correction) Residual.τ by simpa [mem_ball])
  have hg : ContDiff ℝ ∞ (metricValue v) :=
    contDiff_const.add (matrix_smooth (first_smooth hv))
  have hk := matrix_smooth (second_smooth hv)
  have hp : Positive (metricValue v) univ := by
    rw [← local_metric_eq hv hr]
    exact (Residual.domain hy).1.positive
  have he := L0Raw_agrees (Ω := ⊤) (z := z)
    (Residual.on_top (hr.1.fun_comp (fun a : Sym => entries a.val)))
    (Residual.on_top (hr.2.fun_comp (fun a : Sym => entries a.val)))
    (matrix_smooth (first_smooth hv)).contDiffOn hk.contDiffOn
  have hphi := PhiRaw_agrees (Ω := ⊤) (z := z) (b := 0) (Residual.domain hy).1
    (EventuallyEq.of_eq (local_metric_eq hv hr)) (Residual.on_top (local_projection hv hr))
    hg.contDiffOn (local_project_smooth hg hk hp) hp
  have hf := Residual.represents_F hy
  have heq : FRaw z 0 =ᵐ[volume] nonlinear v := Residual.on_volume (he.sub hphi)
  exact ⟨hf.1.trans (heq.fun_comp WithLp.fst), hf.2.trans (heq.fun_comp WithLp.snd)⟩

end Curvature.Extension.Classical.Interior
