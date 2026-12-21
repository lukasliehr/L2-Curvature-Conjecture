import Curvature.Graph.SpatialFlow.Chain
import Curvature.Graph.SpatialFlow.Metric
import Curvature.Graph.SpatialFlow.Operator

/-!
# The strip estimate for the normalized second derivative

For Lemma 28.22 the derivative of R contains no term proportional to
R itself. A mean-value bound uses the first and second metric jets only,
with the differential bounds of U taken on a fixed compact region.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.SpatialFlow

open Harmonic (X)
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Einstein (point spacetime)
open FirstJets (U)
open Einstein (Sym canonicalSet)

local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R₀ Λ M : ℝ} {N : ℕ} {L : Layout Y r R₀ N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A) (i : Strip.Index Z) {t : ℝ}

local notation "J" => Ioo (-Z.c.T) Z.c.T
local notation "D" => Einstein.NormalFlow.box Z.c.T univ

def cost (Z : Plan L Λ M) := 16 * Z.c.C ^ 3 * velocityCost Λ

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem cost_nonneg (Z : Plan L Λ M) : 0 ≤ cost Z :=
  mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans Z.c.C_ge) _))
    (velocityCost_nonneg _)

theorem R_time_bound (ht : t ∈ Strip.times Z) (x : X) :
    ‖deriv (fun s => R O α i (s,x)) t‖ ≤ cost Z *
      (Strip.maximum O α i 2 x + Strip.maximum O α i 1 x ^ 2) := by
  have hs := Strip.time_flow Z ht
  have hz := member O α i hs (Strip.spatial O α i (t,x))
  obtain ⟨h₁,h₂⟩ := velocity_bounds P.lower hz
  have hc := zero_le_one.trans Z.c.C_ge
  have hd := velocityCost_nonneg Λ
  rw [R_time_coeff O α i hs]
  refine (coefficient_bound (data O α i (t,x)) _ _ hc hd
    (FirstJets.P_bound O α i ht x) (FirstJets.P_inv_bound O α i ht x) h₁ h₂).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (second_bound O α i ht x) (pow_le_pow_left₀ (norm_nonneg _)
      (first_bound O α i ht x) 2)) (by positivity)).trans_eq (by unfold cost; ring)

private theorem mean_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {C T u : ℝ} (hC : 0 ≤ C) (h₀ : f 0 = 0)
    (hc : ∀ s ∈ Icc (-T) T, DifferentiableAt ℝ f s)
    (hd : ∀ s ∈ Icc (-T) T, ‖deriv f s‖ ≤ C)
    (hz : 0 ∈ Icc (-T) T) (hu : u ∈ Icc (-T) T) : ‖f u‖ ≤ C * T := by
  have he := (convex_Icc (𝕜 := ℝ) (-T) T).norm_image_sub_le_of_norm_deriv_le
    (f := f) (C := C) hc hd hz hu
  rw [h₀,sub_zero,sub_zero,Real.norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hC)

set_option backward.isDefEq.respectTransparency false in
theorem R_bound (ht : t ∈ Strip.times Z) (x : X) :
    ‖R O α i (t,x)‖ ≤ cost Z * Strip.width Z *
      (Strip.maximum O α i 2 x + Strip.maximum O α i 1 x ^ 2) := by
  let f := fun s => R O α i (s,x)
  have hc (s) (hs : s ∈ Strip.times Z) : DifferentiableAt ℝ f s :=
    ((R_smooth_time O α i x).contDiffAt (isOpen_Ioo.mem_nhds
      (Strip.time_flow Z hs))).differentiableAt (by simp)
  have hb := mul_nonneg (cost_nonneg Z) (add_nonneg (Strip.maximum_nonneg O α i 2 x)
    (sq_nonneg (Strip.maximum O α i 1 x)))
  refine (mean_bound (E := Hessian) (f := f) (T := Strip.width Z) hb ?_ ?_ ?_
    (Strip.zero_mem Z) ht).trans_eq (by ring)
  · exact R_zero O α i x
  · intro s hs
    exact hc s hs
  · intro s hs
    exact R_time_bound O α i hs x

theorem R_uniform (ht : t ∈ Strip.times Z) (x : X) :
    ‖R O α i (t,x)‖ ≤ cost Z * Strip.width Z *
      (Z.c.jet B 2 + Z.c.jet B 1 ^ 2) :=
  (R_bound O α i ht x).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Strip.maximum_le O α i (by norm_num : 1 ≤ (2:ℕ)) x)
      (pow_le_pow_left₀ (Strip.maximum_nonneg O α i 1 x)
        (Strip.maximum_le O α i le_rfl x) 2))
    (mul_nonneg (cost_nonneg Z) (Strip.positive Z).le))

end Curvature.Graph.SpatialFlow
