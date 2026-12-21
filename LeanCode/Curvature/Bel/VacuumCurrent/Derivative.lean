import Curvature.Bel.VacuumCurrent.Along
import Curvature.Bel.VacuumCurrent.Bianchi
import Curvature.Bel.LapseDeformation

/-!
# Derivative of the negative metric dual

For `st:fd021-1:vacuum-current`, compare the derivative of the moving
covector coordinate with the derivative of its three-slot contraction.
The statement applies to the actual derivative on the allowed side.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region
open Current Chart VacuumDivergence

def currentSource (e : Basis Slot ℝ ChartPoint) (G : Current.Metric) (p v : ChartPoint)
    (i : Slot) : ℝ :=
  let D := Rderiv e G p v
  let F := curvatureArray e G p
  correctedFrame (part D F) i 0 0 0 + correctedFrame (part F D) i 0 0 0

variable (R : Region) {U : Set ChartPoint} {G : Current.Metric} {p : ChartPoint}
    (e : Basis Slot ℝ ChartPoint)

theorem current_derivative (hp : p ∈ R.O)
    (hG : IsMetricOn G U) (hu : p ∈ U) (he : EqOn G R.g (R.O ∩ U))
    (hf : Observer.LorentzFrame (G p).toBilinForm e 0) (ht : e 0 = R.T p)
    (v : ChartPoint) (i : Slot) :
    -R.g p (D R.O R.g (R.current R.P) p v) (e i) =
      currentSource e G p v i + 3 *
        ∑ j, entries e (R.bel p) i j 0 0 * e.repr (D R.O R.g R.T p v) j := by
  obtain ⟨Y,hy,hy'⟩ := R.smoothT.extend_chart R.openW
  let V := U ∩ R.W
  have hV : IsOpen V := hG.isOpen.inter R.openW
  have hv : p ∈ V := ⟨hu,hp.1⟩
  have hg := hG.mono hV inter_subset_left
  have hY := hy.mono (show V ⊆ R.W from inter_subset_right)
  have hJ : EqOn (vector e G Y) (R.current R.P) (R.O ∩ V) := by
    intro x hx
    rw [vector,R.P_eq hx.1 hG hx.2.1 he e (hy' hx.1),he ⟨hx.1,hx.2.1⟩]
    rfl
  have hj := ChartSmooth.derivative_eq R.unique hV (vector_smooth e Y hg hY) hJ hp hv
  have hty := ChartSmooth.derivative_eq R.unique R.openW hy (fun _ hx => hy' hx.1) hp hp.1
  have h₀ (j) : Current.coordinates e G p v Y 0 j = if j = 0 then 1 else 0 := by
    simp [Current.coordinates,hy' hp,← ht,Finsupp.single_apply,eq_comm]
  have hq : Qpath e G p v 0 = entries e (R.bel p) :=
    (Qpath_zero e v hG hu).trans (R.bel_array hp hG hu he e).symm
  have h₁ (a j) : Qpath e G p v 0 a 0 j 0 = Qpath e G p v 0 a j 0 0 := by
    rw [hq,entries_apply,entries_apply,R.bel_eq hp]
    have hfr : Observer.LorentzFrame (R.flat hp).toLinearMap e 0 := by
      rw [he ⟨hp,hu⟩] at hf; exact hf
    exact Q_middle (R.curvature_weyl hp) hfr _ _ _ _ _
  have h₂ (a j) : Qpath e G p v 0 a 0 0 j = Qpath e G p v 0 a j 0 0 := by
    rw [← h₁,hq,entries_apply,entries_apply,(R.bel_pairs hp).second]
  have hQ := triple_deriv (D := fun a b c d =>
      correctedFrame (part (Rderiv e G p v) (curvatureArray e G p)) a b c d +
      correctedFrame (part (curvatureArray e G p) (Rderiv e G p v)) a b c d)
    (Qpath_deriv e v hG hu hf)
    (coordinates_deriv e G p v Y ((hy.contDiffAt (R.openW.mem_nhds hp.1)).differentiableAt
      (by simp))) h₀ h₁ h₂ i
  have hh := (vector_deriv e v Y hg hv hY i).unique hQ
  rw [hq] at hh
  simp only [D,R.connection_eq hp hu hG he,hj,hty]
  rw [← hJ ⟨hp,hv⟩,← hy' hp,← he ⟨hp,hu⟩]
  exact hh

end Curvature.Bel.Region
