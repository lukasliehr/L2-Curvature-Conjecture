import Curvature.Initial.Strip.Charts.Inverse
import Curvature.Initial.GraphExtension.Cartesian

/-!
# Regular inverse through both faces

For `st:PI-regx:forced-strip:theorem` a chosen finite time
strictly after time two determines an open inverse domain.
It contains the entire lower half-space and the closed strip.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.Strip.Charts

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip vertical horizontal point)
open Continuity (Incoming region times)
open GraphExtension (U plus Phi_at)
open Sobolev (axis)

structure OpenChart (S : WithTop ℝ) (g k : Field) (f : Label → ℝ) (T : ℝ) : Prop where
  range_eq : U T (plus f) = below T f
  open_set : IsOpen (below T f)
  contains : region 2 f ⊆ below T f
  lower : {x : Ambient | vertical x ≤ -2} ⊆ below T f
  smooth : ContDiffOn ℝ ∞ (phase S f) (below T f)
  regular : ∀ x ∈ below T f, fderiv ℝ (phase S f) x ≠ 0
  flat : ∀ x ∈ below T f, phase S f x ≤ -1 → phase S f x = vertical x
  inverse : ∀ w ∈ strip (Iio T), phase S f (Φ (plus f) w) = w.1
  derivative : ∀ w ∈ strip (Iio T), fderiv ℝ (phase S f) (Φ (plus f) w) (axis 2) =
    (speed (plus f) w)⁻¹
  equation : ∀ x ∈ region 2 f, GraphExtension.Equation T g k (plus f) x

variable {T t : ℝ} {S : WithTop ℝ} {g k : Field}

theorem open_chart (u : Incoming g k S) (hd : Local.Prepared 1 g k)
    (h₂ : 2 < T) (hT : (T:WithTop ℝ) < S) :
    OpenChart S g k u.solution.f T := by
  have he := range_eq u hd h₂ hT
  have h₀ : ((-1:ℝ):WithTop ℝ) < S :=
    (WithTop.coe_lt_coe.mpr (by linarith : (-1:ℝ) < T)).trans hT
  have hf := (Continuity.Flat.collar u hd h₀).height
  have h := GraphExtension.geometry u hd hf (right_mem_Icc.mpr (by norm_num)) h₂ hT
  have ha := agrees u h.chart.rising hT
  have hinv (w : Label) (hw : w ∈ strip (Iio T)) :
      phase S u.solution.f (Φ (plus u.solution.f) w) = w.1 :=
    (ha (h.chart.maps hw)).trans (h.inverse_time w hw)
  refine ⟨he,he ▸ h.isOpen,?_,?_,?_,?_,?_,hinv,?_,h.equation⟩
  · rw [← he,← h.preimage]
    exact inter_subset_left
  · intro x hx
    rw [← he]
    change vertical x ≤ -2 at hx
    have hh := GraphExtension.affine u hf (by linarith : vertical x ≤ -1) (horizontal x)
    refine ⟨(vertical x,horizontal x),⟨by change vertical x < T; linarith,trivial⟩,?_⟩
    change point (horizontal x) (plus _ _) = x
    rw [hh,Graph.point_split]
  · rw [← he]
    exact h.time_smooth.congr ha
  · rw [← he]
    intro x hx
    rw [(ha.eventuallyEq_of_mem (h.isOpen.mem_nhds hx)).fderiv_eq]
    exact h.regular x hx
  · rw [← he]
    rintro _ ⟨w,hw,rfl⟩
    rw [hinv _ hw,Graph.vertical_Φ]
    exact fun ht => (GraphExtension.affine u hf ht w.2).symm
  · intro w hw
    rw [(ha.eventuallyEq_of_mem (h.isOpen.mem_nhds (h.chart.maps hw))).fderiv_eq,
      h.derivative hw]
    change _ * inner ℝ _ (axis (Fin.last 2)) = _
    rw [Graph.q_vertical,mul_one]

end Curvature.Initial.Strip.Charts
