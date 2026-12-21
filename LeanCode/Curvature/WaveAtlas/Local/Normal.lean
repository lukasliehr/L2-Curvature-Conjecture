import Curvature.WaveAtlas.Local.Label

/-!
# The wave pullback in normal labels

Transport vacuum and the scalar time equation to the whole
comparison cylinder in `st:fd203-3:local`. The time vector maps
to the lapse times the unit normal. No spatial label is assumed
harmonic on this cylinder.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)

namespace Local
open Sobolev (axis)
open Einstein.NormalFlow (slab box)
open Einstein.CanonicalData (Field sliceIn)
open Einstein.Cap.Normal (pulled)

namespace Label
variable {Λ T J : ℝ} {Ω U : Set X} {h k : Field} {G : Einstein.X → Sym 4}
    {P : Patch Λ T J Ω h k G} (A : Label P U) {z : Einstein.X} {x : X} {p : ℝ × X}

theorem chart_mem (hz : z ∈ slab T U) :
    A.chart z ∈ slab (2*T) Ω := A.pullback.mapsTo hz

theorem chart_time_normal (hz : z ∈ slab T U) :
    fderiv ℝ A.chart z (axis 0) = Einstein.NormalFlow.lapse G (A.chart z) •
      Einstein.NormalFlow.normal G (A.chart z) :=
  (A.chart_time hz).trans (P.full_setting.V_eq (show A.chart z ∈ slab (2*T) univ from
    ⟨(A.chart_mem hz).1,trivial⟩))

theorem time_metric (hz : z ∈ slab T U) :
    metric A.g z (axis 0) (axis 0) = -(Einstein.NormalFlow.lapse G (A.chart z))^2 := by
  rw [A.pullback.metric _ hz,A.chart_time_normal hz,map_smul (metric G (A.chart z)),smul_apply,map_smul,
    A.wave.normal_unit (A.chart_mem hz),smul_eq_mul,smul_eq_mul]
  ring

theorem initial_lapse (hx : x ∈ U) : (A.g (point 0 x)).val 0 0 = -1 := by
  rw [← Einstein.metric_axis,A.time_metric (Einstein.NormalFlow.point_mem.mpr
    ⟨P.flow_setting.zero,hx⟩),A.chart_zero,P.lapse_zero,one_pow]

theorem shift (hz : z ∈ slab T U) (v : Einstein.X) (hv : v 0 = 0) :
    metric A.g z (axis 0) v = 0 := by
  rw [A.pullback.metric _ hz,A.chart_time_normal hz,map_smul,smul_apply,
    A.wave.normal_pair (A.chart_mem hz),A.chart_deriv hz,hv,mul_zero,smul_zero]

theorem positive (hz : z ∈ slab T U) (v : X) (hv : v ≠ 0) :
    0 < Forms.h A.g z v v := by
  rw [Forms.h_apply,A.pullback.metric _ hz]
  apply P.full_setting.spatial_positive (show A.chart z ∈ slab (2*T) univ from
    ⟨(A.chart_mem hz).1,trivial⟩)
  · rw [A.chart_deriv hz]
    rfl
  · exact (map_ne_zero_iff _ (A.pullback.injective hz)).mpr
      ((map_ne_zero_iff _ Einstein.CanonicalData.slice_injective).mpr hv)

open Matrix in
theorem spatial_pos (hz : z ∈ slab T U) :
    (Einstein.spatial (A.g z).val).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    ((Einstein.symm _).submatrix Fin.succ)) ?_
  intro v hv
  let w : X := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
  have he := A.positive hz w hw
  rw [Forms.h_apply,Einstein.CanonicalSlab.metric_pair,Einstein.CanonicalData.pairing,
    dotProduct,Fin.sum_univ_succ] at he
  simp only [Einstein.CanonicalData.sliceIn_apply,Einstein.point_time,Einstein.point_space,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ (n := 3),zero_mul,mul_zero,zero_add] at he
  rw [star_trivial]
  exact he

theorem normal_metric : Transition.NormalMetric (slab T U) A.g := by
  refine ⟨A.g_smooth,A.regular,?_,?_,?_,fun _ hz => A.spatial_pos hz,fun _ hz => A.shift hz⟩
  · intro z hz
    ext u v
    rw [A.pullback.ricci_map hz,P.vacuum _ (A.chart_mem hz)]
    rfl
  · exact Transition.clock_pullback (c := 1) A.pullback A.g_smooth A.regular A.wave.smooth
      A.wave.regular one_ne_zero (fun y _ => by rw [A.chart_clock,one_mul])
      (fun z hz => P.wave z hz 0)
  · intro z hz
    rw [← Einstein.metric_axis,A.time_metric hz]
    exact neg_neg_of_pos (sq_pos_of_pos (A.wave.lapse_pos (A.chart_mem hz)))

theorem split (hz : z ∈ slab T U) (v w : Einstein.X) :
    metric A.g z v w = -(Einstein.NormalFlow.lapse G (A.chart z))^2 * v 0 * w 0 +
      Forms.h A.g z (spacePart v) (spacePart w) := by
  have he (u : Einstein.X) : u = u 0 • axis 0 + sliceIn (spacePart u) := by
    ext i
    cases i using Fin.cases <;> simp [axis,spacePart]
  have hs (x : X) : metric A.g z (axis 0) (sliceIn x) = 0 := A.shift hz _ rfl
  have hs' (x : X) : metric A.g z (sliceIn x) (axis 0) = 0 :=
    (A.pullback.source.symm _ hz _ _).trans (hs _)
  rw [Forms.h_apply]
  conv_lhs => rw [he v,he w]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hs,hs',A.time_metric hz]
  ring

end Label
end Local
end Curvature.WaveAtlas
