import Curvature.Initial.AngularDecay.Bilinear
import Curvature.Initial.AngularDecay.Closed
import Curvature.Initial.AngularDecay.Incoming
import Curvature.Initial.NormalizedPrefix

/-!
# Rapid decay of every angular remainder

Lemma `st:fd062-2:decay`. The decay proof uses only the smooth
exterior data of the normalized prefix. All the nonuniform
constants may depend on the chosen chart and direction.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem decay (hs : S2 F) (hg : Parabolic.Graph.Data 1 g k)
    (B : ArcChart F w d) : Result F g w d := by
  have hw := B.W hg hs
  have hz := B.Z hg hs
  have hv := B.v hg hs
  have hr : B.Fixed (F.r w g d) 0 := hv.nScalar hg hs
  have hu := B.secondLapse hg hs
  have hp := B.phase hs
  have h₁ := hp.first hs
  have h₂ := hp.second hs
  simp only [deriv_const'] at h₁ h₂
  have he := hw.sub (ArcChart.Fixed.const B d.e)
  have he' := hz.add (ArcChart.Fixed.const B w.val)
  rw [sub_self] at he
  rw [neg_add_cancel] at he'
  exact ⟨h₁.rapid,h₂.rapid,hv.rapid,hu.rapid,hr.rapid,(hr.nScalar hg hs).rapid,
    (B.T₁ hg hs).rapid,(B.T₂ hg hs).rapid,he.rapid,he'.rapid,
    fun v => ((B.T₁ hg hs).tensorD hg hs (ArcChart.Fixed.const B v)).rapid,
    fun v => ((B.T₂ hg hs).tensorD hg hs ((B.projection hg hs v).fixed hs)).rapid,
    fun u v => (hw.vectorPP hg hs u v).rapid,fun u v => (hz.vectorPP hg hs u v).rapid,
    (hw.vectorN hg hs).rapid,(hz.vectorN hg hs).rapid,(hu.nScalar hg hs).rapid,
    fun _ hx => hw.bilinear hg hs hx,fun _ hx => hz.bilinear hg hs hx,
    fun _ hx => B.incoming hg hs hx⟩

theorem of_prefix {C ε : ℝ} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}
    (hs : S2 F) (H : NormalizedPrefix C ε g k Q u 2) (B : ArcChart F w d) :
    Result F g w d :=
  decay hs H.prepared.toData B

end Curvature.Initial.AngularDecay
