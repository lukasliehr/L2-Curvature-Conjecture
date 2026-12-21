import Curvature.WaveAtlas.Forms.Bounds

/-!
# Bounds for a wave slice

Lemma 132.25 (`st:fd203-3:forms`). The length is the intrinsic
rank-two tensor norm in the spatial metric. In a pullback frame
the inverse entries are unchanged. This gives the same constants
in spatial label coordinates and in the original wave coordinates.
-/

open Filter Module Set Matrix
open scoped ENNReal ContDiff Topology Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Forms
open Weighted (X)
open Sobolev (axis)
open Einstein (metric point spacePart spacetime spatial Sym Mat)
open Einstein.CanonicalData (sliceIn)


namespace Setting

variable {L J : ℝ} {O : Set Einstein.X} {G : Einstein.X → Sym 4}
    (P : Setting L J O G) {z : Einstein.X}
include P

def length (P : Setting L J O G) (hz : z ∈ O) :=
  Tensor.metricNorm (P.flat hz) (Tensor.ofBilinear (k G z).toBilinForm)

theorem spatial_gram (hz : z ∈ O) :
    (Matrix.of fun i j => P.flat hz (axis i) (axis j)) = spatial (G z).val := by
  ext i j
  exact h_axis G z i j

theorem length_bound (hz : z ∈ O) : P.length hz ≤ K₂ L J := by
  let b := RicciCoordinates.basis 3
  have he (i : Fin 3) : b i = axis i := RicciCoordinates.basis_apply i
  have hm : (Matrix.of fun i j => P.flat hz (b i) (b j)) = spatial (G z).val := by
    ext i j
    rw [Matrix.of_apply,he,he,P.flat_apply,h_axis]
  refine length_le (H := P.flat hz) (k G z).toBilinForm b P.positive P.first_pos
    (fun u v => P.metric_on.symm _ hz (sliceIn u) (sliceIn v)) ?_ ?_
  · rw [hm]
    exact P.spatial_entry hz
  · intro i j
    rw [he,he,ContinuousLinearMap.toBilinForm_apply]
    exact P.k_entry hz i j

theorem quadratic (hz : z ∈ O) (v : X) : |k G z v v| ≤ K₂ L J * h G z v v := by
  have hn : 0 ≤ h G z v v := by
    by_cases he : v = 0
    · simp [he]
    exact (P.spacelike hz v he).le
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (P.flat hz).toLinearMap)
    (fun a b => P.metric_on.symm _ hz (sliceIn a) (sliceIn b))
    (P.spacelike hz) (show finrank ℝ X = 3 by simp [X,Sobolev.Domain])
  exact (diagonal (H := P.flat hz) (k G z).toBilinForm b hb v).trans
    (mul_le_mul_of_nonneg_right (P.length_bound hz) hn)

theorem bounds (hz : z ∈ O) :
    L⁻¹ ≤ Einstein.NormalFlow.lapse G z ∧ Einstein.NormalFlow.lapse G z ≤ L ∧
    P.length hz ≤ K₂ L J ∧ ∀ v, |k G z v v| ≤ K₂ L J * h G z v v :=
  ⟨(P.lapse_bounds hz).1,(P.lapse_bounds hz).2,P.length_bound hz,P.quadratic hz⟩

end Setting
end Curvature.WaveAtlas.Forms
