import Curvature.WaveAtlas.Collar.Parameters
import Curvature.Geometry.FoliatedMetric.Second
import Curvature.Geometry.MetricTransport.Wave

/-!
# Clock, orientation and velocity in the collar

For `st:graph-a:setting` use the lapse, metric and second form of
the actual smooth zero-shift product. No change of spatial labels
is involved in the definition of the product-time derivative.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
open NormalFoliation (Data)
open Einstein (point spacetime)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "Q₄" => 𝓘(ℝ,Einstein.X)


namespace CollarProduct

open NormalFoliation.Data (timeField)

variable {p : CollarParameters} {D : MaximalData}
    (d : Data (E := X) p.interval D.M)

theorem clock_gradient (q : p.Product D) :
    gradient A d.metric clock q = -((d.lapseValue q)^2)⁻¹ • timeField X q := by
  rw [Coarea.ZeroShift.clock_gradient,Data.T,smul_smul,neg_mul,← sq,inv_pow]

theorem future_time (q : p.Product D) : d.orientation.future q (timeField X q) := by
  have hh := (d.time_time q).trans_lt (neg_neg_of_pos (sq_pos_of_pos (d.lapse_pos q)))
  exact ⟨hh,hh⟩

theorem future_iff_clock (q : p.Product D) (v : TangentSpace A q) :
    d.orientation.future q v ↔ Timelike d.metric v ∧ d.metric q (-gradient A d.metric clock q) v < 0 := by
  change Timelike d.metric v ∧ d.metric q v (timeField X q) < 0 ↔ _
  rw [clock_gradient d,neg_smul,neg_neg,map_smul,smul_apply,
    d.metric_symm q (timeField X q),smul_neg_iff_of_pos_left
      (inv_pos.mpr (sq_pos_of_pos (d.lapse_pos q)))]

theorem future_iff_dt_pos (q : p.Product D) (v : TangentSpace A q) :
    d.orientation.future q v ↔ Timelike d.metric v ∧ 0 < mvfderiv A clock q v := by
  rw [future_iff_clock,map_neg,neg_apply,d.smooth.gradient_pairing,
    neg_lt_zero]

theorem clock_normal (q : p.Product D) :
    normal A d.metric clock q = d.T q ∧ lapse A d.metric clock q = d.lapseValue q :=
  ⟨Coarea.ZeroShift.normal_eq d q,Coarea.ZeroShift.lapse_eq d q⟩

theorem label_velocity (s : p.interval) (x : D.M) :
    mfderiv R₁ A (fun u : p.interval => (u,x)) s (1:ℝ) =
      d.lapseValue (s,x) • d.T (s,x) := by
  rw [Data.T,smul_inv_smul₀ (d.lapse_pos _).ne']
  erw [modelWithCornersSelf_prod,mfderiv_prod_left (I := R₁) (I' := S) (x₀ := s) (y₀ := x)]
  rfl

def secondLength (s : p.interval) (x : D.M) :=
  (d.riemannian s s.property).tensorNorm (Tensor.ofFormField (d.second s) x)

theorem slice_metric (s : p.domain) :
    inducedField S A (Subtype.val ∘ identify D s) d.metric = d.h s :=
  d.leaf_metric s

theorem slice_second (s : p.domain) :
    Hypersurface.secondForm S A d.smooth (Subtype.val ∘ identify D s)
      (fun x => d.T (s,x)) = d.second s := by
  erw [Data.second,dif_pos (show s.val ∈ p.interval from s.property)]
  rfl

end CollarProduct
end Curvature.WaveAtlas
