import Curvature.Initial.AngularFiniteness.Derivatives
import Curvature.Initial.AngularFiniteness.Paths
import Curvature.Initial.AngularFiniteness.Volume

/-!
# Finiteness of all angular quantities from rapid decay

Final step of `st:fd062-2:decay`. There is no uniformity
requirement on the decay constants over directions. The time
suprema are ordinary suprema on the closed interval.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AngularFiniteness
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box dV)
open ForcedStrip (Phase Direction S2 AmbientTensor)
open ForcedStrip.Norms (leafH mixedH horizontal mixedComponents componentsH
  timeLp timeSup timeMeasure stripLp stripSup)
open Sobolev (axis)
open RicciCoordinates (Mat form)
open AngularDecay (Rapid)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Local (rotate)
open Continuity (Prepared)
open AngularDecay (Result)

variable {C ε : ℝ} {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem first_lapse (h : Result F g w d) : F.firstLapseSize w g d < ⊤ := by
  simp only [Phase.firstLapseSize,ENNReal.add_lt_top]
  exact ⟨⟨⟨⟨⟨(profile h.v (by norm_num : (1:ℝ) ≤ 3)).sup,
    (profile h.v (by norm_num : (2:ℝ) ≤ 3)).mixed 2⟩,(decay h.v).sup⟩,
    (profile h.r (by norm_num : (1:ℝ)/2 ≤ 3)).mixed 2⟩,
    (profile h.r (by norm_num : (-1:ℝ)/2 ≤ 3)).sup⟩,
    (profile h.Nr (by norm_num : (-3:ℝ)/2 ≤ 3)).mixed 2⟩

section
variable {f dt : Label → ℝ} (hF : S2 F) (hp : Prepared C ε g k)
    (hm : GraphMeasures.Data 2 (rotate (F.Q w) g) f dt) (hf : EqOn (F.f w) f (box 2))
    (h : Result F g w d)

include hp hm hf h

theorem first_normal : F.firstNormalSize w g d < ⊤ := by
  simp only [Phase.firstNormalSize,ENNReal.add_lt_top]
  exact ⟨⟨⟨⟨⟨⟨bulk hm hf (tensor_decay hp (decay h.T₁)),bulk hm hf (derivative hp h.D₁)⟩,
    vector_sup hp (A := F.W w g d) (e := d.e) (decay h.W)⟩,
    bulk hm hf (vectorPP hp h.PPW h.bilinearW)⟩,
    vector_mixed h.NW 2 (by norm_num : (1:ℝ)/2 ≤ 3)⟩,
    vector_horizontal h.W 2 (by norm_num : (2:ℝ) ≤ 3)⟩,
    vector_horizontal h.W ⊤ (by norm_num : (5:ℝ)/4 ≤ 3)⟩

theorem second_normal : F.secondNormalSize w g d < ⊤ := by
  simp only [Phase.secondNormalSize,ENNReal.add_lt_top]
  exact ⟨⟨⟨bulk hm hf (vectorPP hp h.PPZ h.bilinearZ),
    vector_mixed h.NZ 2 (by norm_num : (1:ℝ)/2 ≤ 3)⟩,
    vector_horizontal h.Z 2 (by norm_num : (2:ℝ) ≤ 3)⟩,
    vector_horizontal h.Z ⊤ (by norm_num : (5:ℝ)/4 ≤ 3)⟩

include hF

theorem second_lapse : F.secondLapseSize w g d < ⊤ := by
  simp only [Phase.secondLapseSize,ENNReal.add_lt_top]
  exact ⟨⟨⟨(profile h.secondLapse (by norm_num : (3:ℝ)/2 ≤ 3)).mixed 2,
    (profile h.secondLapse (by norm_num : (1:ℝ)/2 ≤ 3)).sup⟩,
    (profile h.Nw (by norm_num : (-1:ℝ)/2 ≤ 3)).mixed 2⟩,
    bulk hm hf (projected hp hF h.D₂)⟩

theorem of_graph : AtDirection g F w d :=
  ⟨first_lapse h,first_normal hp hm hf h,second_lapse hF hp hm hf h,second_normal hp hm hf h,
    path h.v,fun i => path (coordinate h.W i),fun i => path (coordinate h.Z i)⟩

end

theorem of_rapid (hF : S2 F) (hp : Prepared C ε g k)
    (hm : GraphMeasures.Data 2 (rotate (F.Q w) g) (F.f w) (F.dt w)) (h : Result F g w d) :
    AtDirection g F w d :=
  of_graph hF hp hm (fun _ _ => rfl) h

theorem of_prefix {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (hF : S2 F) (H : NormalizedPrefix C ε g k (F.Q w) u 2)
    (hf : EqOn (F.f w) u.solution.f (box 2)) (h : Result F g w d) :
    AtDirection g F w d :=
  of_graph hF H.prepared H.measures hf h

end Curvature.Initial.AngularFiniteness
