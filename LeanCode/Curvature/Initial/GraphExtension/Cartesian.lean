import Curvature.Initial.GraphExtension.Geometry

/-!
# Ambient Cartesian derivatives along the original graph

For `st:fd067-1:rapid-field`, smoothness on a neighbourhood
of the graph is recorded separately from the quantitative bound.
All differentiation precedes the restriction to the graph.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GraphExtension

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip labels phase)
open Continuity (Incoming times box region Prefix)
open Sobolev (axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b c : ℝ} {S : WithTop ℝ} {g k : Field} {f dt : Label → ℝ}

def Cartesian (b : ℝ) (Y : Label → Ambient) (j : ℕ) (T : Ambient → E) : Prop :=
  (∃ V : Set Ambient, IsOpen V ∧ MapsTo Y (box b) V ∧ ContDiffOn ℝ ∞ T V) ∧ Rapid b Y j T

theorem Chart.cartesian (h : Chart g k b c (plus f))
    {T : Ambient → E} (hs : ContDiffOn ℝ ∞ T (U c (plus f)))
    {j : ℕ} (hr : Rapid b (Φ (plus f)) j T) :
    Cartesian b (Φ f) j T := by
  refine ⟨⟨U c (plus f),h.open_U,h.maps_original,hs⟩,fun m => ?_⟩
  obtain ⟨C,hC,H⟩ := hr m
  refine ⟨C,hC,?_⟩
  rintro ⟨s,y⟩ hw β hβ
  rw [← Phi_at hw.1.1]
  exact H _ hw β hβ

structure DecayOn (b c : ℝ) (g : Field) (f : Label → ℝ) : Prop where
  lapse : ∀ j, Cartesian b (Φ f) j (fun x => GraphExtension.lapse c g (plus f) x - 1)
  normal : ∀ j, Cartesian b (Φ f) j (fun x => GraphExtension.normal c g (plus f) x - axis (Fin.last 2))
  theta : ∀ j, Cartesian b (Φ f) j (GraphExtension.theta c g (plus f))
  gauss : ∀ j, Cartesian b (Φ f) j (GraphExtension.gauss c g (plus f))
  Na : ∀ j, Cartesian b (Φ f) j (GraphExtension.Na c g (plus f))

theorem restrict_fields (h : Chart g k b c (plus f)) (hf : Fields b c g (plus f)) :
    DecayOn b c g f :=
  ⟨fun j => h.cartesian (h.smooth_lapse.sub contDiffOn_const) (hf.lapse j),
    fun j => h.cartesian (h.smooth_normal.sub contDiffOn_const) (hf.normal j),
    fun j => h.cartesian h.smooth_theta (hf.theta j),
    fun j => h.cartesian h.smooth_gauss (hf.gauss j),
    fun j => h.cartesian h.smooth_Na (hf.Na j)⟩

theorem Geometry.derivative (h : Geometry b c g k f dt)
    {w : Label} (hw : w ∈ strip (Iio c)) (v : Ambient) :
    fderiv ℝ (time c (plus f)) (Φ (plus f) w) v =
      (speed (plus f) w)⁻¹ * ⟪Graph.q (slope (plus f) w),v⟫ :=
  h.chart.rising.derivative_phase 0 hw v

theorem Geometry.added (h : Geometry b c g k f dt)
    {s : ℝ} (hs : s < -2) (y : Plane) :
    Φ (plus f) (s,y) = Graph.point y s ∧ Flat c g k (plus f) (Φ (plus f) (s,y)) :=
  ⟨Continuity.Flat.position (below hs) y,h.flat _ (by rw [Graph.vertical_Φ,below hs]; exact hs)⟩

end Curvature.Initial.GraphExtension
