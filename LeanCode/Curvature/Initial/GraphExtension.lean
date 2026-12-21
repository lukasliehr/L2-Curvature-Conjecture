import Curvature.Initial.GraphExtension.Cartesian
import Curvature.Initial.GraphExtension.Decay
import Curvature.Initial.Continuity.Rotation.Prepared
import Curvature.Initial.Continuity.Prepared

/-!
# An open extension of each incoming graph prefix

Lemma `st:fd067-1:graph-extension`. One finite positive margin
and the same inverse labels give the phase equation and the
Cartesian bounds at all orders. No lapse assumption is used.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension
open Parabolic.Graph (Field Plane)
open Continuity (Incoming times)

variable {C ε b : ℝ} {S : WithTop ℝ} {g k : Field}

theorem graph_extension (u : Incoming g k S) (hd : Local.Prepared 1 g k)
    (hflat : ∀ t ∈ times (-1), ∀ y, u.solution.f (t,y) = t)
    (hb : b ∈ Icc (-1:ℝ) 2) (hs : (b:WithTop ℝ) < S) :
    ∃ e : ℝ, 0 < e ∧ (↑(b+e) : WithTop ℝ) < S ∧
      Geometry b (b+e) g k u.solution.f u.solution.dt ∧ DecayOn b (b+e) g u.solution.f := by
  obtain ⟨c,hbc,hc⟩ := Local.Maximal.later hs
  refine ⟨c-b,sub_pos.mpr hbc,?_⟩
  rw [add_sub_cancel]
  have hg := geometry u hd hflat hb hbc hc
  exact ⟨hc,hg,restrict_fields hg.chart hg.chart.fields⟩

theorem rotated {Q : RicciCoordinates.Mat 3} (hQ : Q.transpose * Q = 1)
    (h : Continuity.Prepared C ε g k) (u : Incoming (Local.rotate Q g) (Local.rotate Q k) S)
    (hflat : ∀ t ∈ times (-1), ∀ y, u.solution.f (t,y) = t)
    (hb : b ∈ Icc (-1:ℝ) 2) (hs : (b:WithTop ℝ) < S) :
    ∃ e : ℝ, 0 < e ∧ (↑(b+e) : WithTop ℝ) < S ∧
      Geometry b (b+e) (Local.rotate Q g) (Local.rotate Q k) u.solution.f u.solution.dt ∧
      DecayOn b (b+e) (Local.rotate Q g) u.solution.f :=
  graph_extension u (Continuity.Rotation.prepared hQ h.local_data) hflat hb hs

end Curvature.Initial.GraphExtension
