import Curvature.Registration.Strip.Columns
import Curvature.Registration.TerminalMargin.Germs

/-!
# The oriented isometry and the two cap identities

For `st:fd188-1:strip`, undo the height map and then apply the
physical graph parametrization. The lower graph is exactly the
preimage of the lower cap, including all retained spatial labels.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.StripPlacement
open Harmonic (X)
open Temporal (Leaf Model)
open TerminalMargin (graph)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)
variable {K v₀ η : ℝ} {W : StripWindow K v₀} {p : FamilyParameters}
    {B : SignedWitness true p.M η} {q : W.Original W.b} {ψ : StripCap W B.R}
    (Z : StripPlacement W p B q ψ) {x : X} {z : Model}

theorem maps (hz : z ∈ p.strip Z.h) :
    Z.Φ z ∈ Z.L.P '' Z.params.Eplus Z.params.b₀ :=
  mem_image_of_mem Z.L.P (Z.inv_mem hz)

theorem inverse (hz : z ∈ p.strip Z.h) : Z.L.Φ (Z.Φ z) = B.R.Y z := by
  have he : B.R.coordinates.toFun (Z.L.Φ (Z.Φ z)) = Einstein.spacetime z :=
    (Z.L.value (Z.inv_mem hz)).trans
      (congrArg Einstein.spacetime (Z.L.inverse_right (Z.strip_mem hz)).2)
  have hc : Z.L.Φ (Z.Φ z) ∈ B.R.coordinates.source := Z.L.chart (Z.maps hz)
  exact (B.R.coordinates.left_inv' hc).symm.trans
    ((congrArg B.R.coordinates.invFun he).trans (B.R.coordinate_inverse z.1 z.2))

theorem past_iff (hz : z ∈ p.strip Z.h) : W.clock (Z.Φ z) = -W.d ↔ z.1 = Z.h z.2 := by
  have ht := Z.L.time (Z.inv_mem hz)
  change W.clock (Z.L.P (Z.L.inv z)) = -W.d ↔ _
  rw [ht]
  refine (show (Z.L.inv z).1 = -W.d ↔ (Z.L.inv z).1 = Z.params.b₀ from
    ⟨fun h => h.trans Z.bottom.symm,fun h => h.trans Z.bottom⟩).trans ?_
  obtain ⟨s,_,he,hv⟩ := Z.L.columns.strip_inverse (Z.strip_mem hz)
  constructor
  · intro h
    change (TerminalMargin.inverse Z.params Z.L.h z).1 = Z.params.b₀ at h
    rw [he] at h
    exact hv.symm.trans (congrArg (fun u => Z.L.h (u,z.2)) h)
  · intro h
    have H := Z.inv_graph hz.1
    rw [← h,Prod.mk.eta] at H
    exact congrArg Prod.fst H

theorem cap_normal (hx : ‖x‖ < p.R₂) :
    mfderiv A A Z.L.Φ (Z.Φ (0,x)) (normal A W.metric W.clock (Z.Φ (0,x))) =
      B.R.T (Z.L.Φ (Z.Φ (0,x))) := by
  rw [Z.on_cap hx]
  let y : W.Slice W.cap := ⟨Z.L.P (0,x),Z.L.time (Z.finish hx)⟩
  exact (Z.L.cap y (mem_image_of_mem Z.L.P (Z.finish hx))).2.2

theorem germ (hz : z ∈ p.strip Z.h) (a : W.Cut) (ha : Z.Φ z ∈ (extChartAt A a).source) :
    Coarea.ExtendsAt ∞ (p.strip Z.h) z (extChartAt A a ∘ Z.Φ) := by
  obtain ⟨f,U,ho,hm,hf,he⟩ := Z.L.inverse_germ (Z.strip_mem hz)
  obtain ⟨g,V,hv,hn,hg,he'⟩ := Z.L.lift_germ (Z.inv_mem hz) a ha
  have heq : f z = Z.L.inv z := he ⟨Z.strip_mem hz,hm⟩
  refine ⟨g ∘ f,U ∩ f ⁻¹' V,hf.continuousOn.isOpen_inter_preimage ho hv,
    ⟨hm,by rw [mem_preimage,heq]; exact hn⟩,
    hg.comp (hf.mono inter_subset_left) inter_subset_right,?_⟩
  intro w hw
  have H := he ⟨Z.strip_mem hw.1,hw.2.1⟩
  have hV : f w ∈ V := hw.2.2
  rw [H] at hV
  exact (congrArg g H).trans (he' ⟨Z.inv_mem hw.1,hV⟩)

def embedding : StripEmbedding W p B.R Z.h where
  Φ := Z.Φ
  Ψ := Z.L.Φ
  O := Z.L.P '' Z.params.Eplus Z.params.b₀
  maps := fun _ h => Z.maps h
  smooth := Z.smooth
  germs := fun _ h => Z.germ h
  isometry := Z.L.isometry
  future := Z.L.future
  inverse := fun _ h => Z.inverse h
  past := fun _ h => Z.past_iff h
  normal := fun _ h => Z.cap_normal h

theorem cap_value (hx : ‖x‖ < p.R₂) :
    W.upper (Z.data.capInverse x) = ψ.symm (B.R.ι x) := by
  have hp := p.radii.2.2.2.2.2
  exact Z.chart.upper_inverse Z.size.1 Z.physical Z.cover
    (hx.trans (hp.1.trans (lt_add_of_pos_right _ hp.2))).le

theorem terminal (hx : ‖x‖ < p.R₂) : (ψ.symm (B.R.ι x)).val = (Z.Φ (0,x)).val := by
  rw [← Z.cap_value hx,Z.on_cap hx,Z.L.cap_inverse _ (hx.trans Z.top_radius)]
  exact W.full_apply _ W.oldTime_cap _

theorem boost (hx : ‖x‖ < p.R₂) :
    -B.R.g (Z.embedding.Ψ (Z.embedding.graphMap x)) (Z.embedding.T₀ x)
      (B.R.T (Z.embedding.Ψ (Z.embedding.graphMap x))) ≤ 5/4 := by
  change Boost.value A A W.metric B.R.g W.clock B.R.τ Z.L.Φ (Z.Φ (Z.h x,x)) ≤ 5/4
  rw [Z.on_graph hx]
  exact Z.L.boost _ (Z.start hx)

theorem metric (hx : ‖x‖ < p.R₂) (v : X) :
    (9*p.A)⁻¹ * ‖v‖^2 ≤ Z.embedding.graphMetric x v v ∧
    Z.embedding.graphMetric x v v ≤ 9*p.A * ‖v‖^2 := by
  have he : Z.embedding.graphMap =ᶠ[𝓝 x] fun y => Z.L.P (Z.params.b₀,y) :=
    (isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hx)).mono
      fun _ hy => Z.on_graph (mem_ball_zero_iff.mp hy)
  have hh : Z.embedding.graphMetric x =
      inducedField S A (fun y => Z.L.P (Z.params.b₀,y)) W.metric x := by
    ext a b
    rw [StripEmbedding.graphMetric,inducedField_apply,inducedField_apply,
      he.mfderiv_eq (I := S) (I' := A),he.eq_of_nhds]
  rw [hh,inducedField_apply]
  obtain ⟨hl,hu⟩ := Z.L.slice_metric (Z.start hx) v
  have hp := p.A_pos
  have hc : 8*p.A ≤ 9*p.A := by linarith
  have hi : (9*p.A)⁻¹ ≤ (8*p.A)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hc
  exact ⟨(mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

end Curvature.Registration.StripPlacement
