import Curvature.Restart.NormalBounds.Dilation.Rescale
import Curvature.ClassicalLapse.InitialCharts.End

/-!
# The actual end chart and its inverse

The chart need agree with the dilation only on its source. Both
the values and the derivatives of the inverse charts agree on the
target, so the component identity uses no off-domain values.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.NormalBounds

open Harmonic (metricMatrix)
open ClassicalLapse (Ω EndData InitialCharts arrayConstant chartArray)
open Extension.Classical (Wnorm MemW classicalPartial MatArray entries)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Dilation
variable {d : MaximalData} {H : EndData d}
    {g k : BilinearField I d.M} {n : d.M → ℝ} {U : ℕ → ℝ}

namespace ChartBound
variable (C : InitialCharts H)

theorem inverse_eq {y : X} (hy : y ∈ exterior 2) :
    (C.A.chart 0).symm y = H.endChart.symm y := by
  let p := H.endChart.symm y
  have hp : p ∈ H.Φ.source := H.end_source.le (H.endChart.map_target (H.smaller hy))
  have he : C.A.chart 0 p = y := (C.end_eq p hp).trans
    ((H.end_eq p).symm.trans (H.endChart.right_inv (H.smaller hy)))
  exact (congrArg (C.A.chart 0).symm he.symm).trans
    ((C.A.chart 0).left_inv (C.end_source.symm.le hp))

theorem form_eq (g : BilinearField I d.M) {y : X} (hy : y ∈ exterior 2) :
    C.A.form g 0 y = H.R^2 • chartArray H.Φ g (H.R • y) := by
  have he : (C.A.chart 0).symm =ᶠ[𝓝 y] H.endChart.symm :=
    ((exterior 2).isOpen.eventually_mem hy).mono fun _ hz => inverse_eq C hz
  rw [← H.end_array g (H.smaller hy)]
  unfold ClassicalLapse.Atlas.form chartArray metricMatrix Curvature.Atlas.coefficients
  rw [he.mfderiv_eq («I» := I) (I' := I),he.eq_of_nhds]

theorem scaled_form (g : BilinearField I d.M) :
    Scaled H.R 2 (chartArray H.Φ g) (C.A.form g 0) := by
  intro x hx
  rw [form_eq C g (maps H.pos hx),smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ H.pos.ne'),
    one_smul,smul_inv_smul₀ H.pos.ne']

theorem scaled_scalar (n : d.M → ℝ) :
    Scaled H.R 0 (n ∘ H.Φ.symm) (C.A.scalar n 0) := by
  intro x hx
  have ht : x ∈ H.Φ.target :=
    H.target.symm.le (show x ∈ exterior H.R from lt_trans (show H.R < 2 * H.R by linarith [H.pos]) hx)
  have he := C.end_eq _ (H.Φ.map_target ht)
  rw [H.Φ.right_inv ht] at he
  rw [pow_zero,one_smul,ClassicalLapse.Atlas.scalar,Function.comp_apply,Function.comp_apply,← he,
    (C.A.chart 0).left_inv (C.end_source.symm.le (H.Φ.map_target ht))]

variable (h : ChartBound C.A g k n U)
include h

theorem scaled_first :
    Scaled H.R 3 (classicalGradient (chartArray H.Φ g)) (C.A.first g 0) :=
  (scaled_form C g).gradient H.pos (h.smooth 0).1

theorem scaled_df :
    Scaled H.R 1 (classicalGradient (n ∘ H.Φ.symm)) (C.A.df n 0) :=
  (scaled_scalar C n).gradient H.pos (h.smooth 0).2.2

theorem mem_dilate (q : ℕ) :
    MemW (exterior (2*H.R)) q 2 (classicalGradient (chartArray H.Φ g)) ∧
    MemW (exterior (2*H.R)) q 2 (chartArray H.Φ k) ∧
    Wnorm (exterior (2*H.R)) q 2 (classicalGradient (chartArray H.Φ g)) +
      Wnorm (exterior (2*H.R)) q 2 (chartArray H.Φ k) ≤ ENNReal.ofReal (U q) := by
  obtain ⟨hg,hk,_⟩ := h.mem q 0
  have hh := scaled_first C h
  have hs := scaled_form C k
  exact ⟨hh.mem H.pos (h.first_smooth 0) hg,hs.mem H.pos (h.smooth 0).2.1 hk,
    (add_le_add (hh.W H.radius (by decide) (h.first_smooth 0) q)
      (hs.W H.radius le_rfl (h.smooth 0).2.1 q)).trans (le_self_add.trans (h.size q 0))⟩

theorem pointwise_dilate (q : ℕ) {x : X} (hx : x ∈ exterior (2*H.R)) :
    ‖D q (classicalGradient (chartArray H.Φ g)) x‖ +
      ‖D q (chartArray H.Φ k) x‖ + ‖D q (classicalGradient (n ∘ H.Φ.symm)) x‖ ≤
      3^((q:ℝ)/2) * arrayConstant * U (q+2) :=
  (add_le_add (add_le_add (((scaled_first C h).ordered H.pos (h.first_smooth 0) q).length H.radius hx)
    (((scaled_form C k).ordered H.pos (h.smooth 0).2.1 q).length H.radius hx))
    (((scaled_df C h).ordered H.pos (h.df_smooth 0) q).length H.radius hx)).trans
      (h.pointwise q 0 _ (maps H.pos hx))

end ChartBound
end Curvature.Restart.NormalBounds
