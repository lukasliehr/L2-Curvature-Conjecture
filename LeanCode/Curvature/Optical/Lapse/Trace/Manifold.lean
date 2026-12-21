import Curvature.Optical.Lapse.Trace.Geometry
import Curvature.Optical.Lapse.Trace.Array
import Curvature.Geometry.Current.Invariant

/-!
# Arrays on a global transverse chart

For Lemma 75.9 (`st:first-optical:connection-lapse:trace`),
the differential length is the Hilbert–Schmidt norm in any
orthonormal source frame, for the underlying real inner product
of the target. No dependence on the array dimension is introduced.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Lapse
open Harmonic (X volumeMeasure)
open Bel.Phase (Plane split)
open SpatialCap (Comparable)
open ChartData (plane velocity)
local notation "S" => 𝓘(ℝ,X)
local notation "I₀" => 𝓘(ℝ,ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : BilinearField S M} (hg : IsRiemannian S g) {x : M}
    {f : M → E} {K m p : ℝ} (e : X ≃ₘ^∞⟮S,S⟯ M)

def derivativeLength (f : M → E) (x : M) :=
  Current.length (fun i => mvfderiv S f x ((hg.exists_ortho x).choose i))

theorem derivativeLength_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Basis ι ℝ (TangentSpace S x)) (hB : Observer.OrthoFrame (g x).toBilinForm B) :
    derivativeLength hg f x = √(∑ i, ‖mvfderiv S f x (B i)‖^2) :=
  congrArg Real.sqrt (Current.norm_sum_invariant (hg.exists_ortho x).choose_spec
    hB (mvfderiv S f x).toLinearMap)

theorem direction (f : M → E) (x : M) (v : TangentSpace S x) :
    ‖mvfderiv S f x v‖ ≤ √(g x v v) * derivativeLength hg f x := by
  obtain ⟨B,hB⟩ := hg.exists_ortho x
  rw [derivativeLength_frame hg B hB]
  change _ ≤ √((g x).toBilinForm v v) * _
  rw [hB.squared]
  conv_lhs => rw [← B.sum_repr v,map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul,norm_smul,Real.norm_eq_abs]
  have H := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => |B.repr v i|) (fun i => ‖mvfderiv S f x (B i)‖)
  simpa only [sq_abs] using H

omit [IsManifold S ∞ M] in
theorem velocity_derivative (hf : ContMDiff S 𝓘(ℝ,E) 1 f) (s : ℝ) (u : Plane) :
    deriv (fun t => f (plane e t u)) s = mvfderiv S f (plane e s u) (velocity e s u) := by
  have he : HasDerivAt (fun t : ℝ => (t,u)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s u)
  have hc := (contMDiff_iff_contDiff.mp (hf.comp (e.contMDiff.of_le (by simp)))).differentiable
    one_ne_zero (split (s,u))
  have hh := hc.hasFDerivAt.comp_hasDerivAt s (split.hasFDerivAt.comp_hasDerivAt s he)
  refine hh.deriv.trans ?_
  rw [← mfderiv_eq_fderiv,mfderiv_comp _ (hf.mdifferentiable one_ne_zero _)
    (e.mdifferentiable (by simp) _)]
  rfl

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem manifold_array_trace (hK : 1 ≤ K) (hc : ∀ x, Comparable K (inducedField S S e g x))
    (hf : ContMDiff S 𝓘(ℝ,E) 1 f) (hm : 2 ≤ m) (hp : 1 < p)
    (hi : MemLp f (ENNReal.ofReal ((m-1)*(p/(p-1)))) (volumeMeasure hg))
    (hd : MemLp (derivativeLength hg f) (ENNReal.ofReal p) (volumeMeasure hg)) (v : ℝ) :
    (∫⁻ x, ‖f x‖ₑ ^ m ∂ChartData.area hg e v) ≤
      ENNReal.ofReal m * ENNReal.ofReal K ^ 3 *
        eLpNorm f (ENNReal.ofReal ((m-1)*(p/(p-1)))) (volumeMeasure hg) ^ (m-1) *
        eLpNorm (derivativeLength hg f) (ENNReal.ofReal p) (volumeMeasure hg) := by
  have hΦ : Measurable (ChartData.Φ e) := e.continuous.measurable.comp split.continuous.measurable
  refine array_trace (u := f) hΦ hK (ChartData.volume_le hg e hK hc) (ChartData.area_le hg e hK hc)
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl) hm hf.continuous.norm.measurable
    hi.2 hd.aestronglyMeasurable.aemeasurable ?_ ?_ v
  · intro u
    exact (contMDiff_iff_contDiff.mp (hf.comp (e.contMDiff.of_le (by simp)))).comp
      (split.contDiff.comp (contDiff_id.prodMk contDiff_const))
  · intro s u
    change ‖deriv (fun t => f (plane e t u)) s‖ ≤ _
    rw [velocity_derivative e hf]
    exact (direction hg f _ _).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (ChartData.velocity_bound e hc _ _)) (Real.sqrt_nonneg _))

end Curvature.Optical.Lapse
