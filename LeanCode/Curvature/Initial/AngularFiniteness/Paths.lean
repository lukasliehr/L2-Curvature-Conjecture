import Curvature.Initial.AngularFiniteness.Basic
import Curvature.Initial.ForcedStrip.VectorTrace.Path

/-!
# Traces and time norms of the rapidly decreasing pullbacks

Use the order-three Sobolev path from the decay hypothesis,
then lower the order without changing the distribution.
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

variable {C ε : ℝ} {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Profile (u : ℝ → ℝ≥0∞) : Prop where
  measurable : AEMeasurable u timeMeasure
  sup : timeSup u < ⊤

namespace Profile
variable {u : ℝ → ℝ≥0∞}

theorem mixed (h : Profile u) (p : ℝ≥0∞) : timeLp p u < ⊤ := by
  letI : IsFiniteMeasure timeMeasure := by unfold timeMeasure times; infer_instance
  rw [timeLp,if_pos h.measurable]
  have ht := memLp_const (μ := timeMeasure) (p := p) (timeSup u).toReal
  refine lt_of_le_of_lt (eLpNorm_mono_enorm_ae ?_) ht.2
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc]
    with s hs
  rw [enorm_eq_self,← ofReal_norm,Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h.sup.ne]
  exact le_iSup₂_of_le s hs le_rfl

theorem sum {ι : Type*} [Fintype ι] {U : ι → ℝ → ℝ≥0∞} (h : ∀ i, Profile (U i)) :
    Profile (fun s => ∑ i, U i s) := by
  refine ⟨Finset.aemeasurable_fun_sum _ fun i _ => (h i).measurable,?_⟩
  have ht : (∑ i, timeSup (U i)) < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => (h i).sup
  exact lt_of_le_of_lt (iSup_le fun s => iSup_le fun hs =>
    Finset.sum_le_sum fun i _ => le_iSup₂_of_le s hs le_rfl) ht

end Profile

private theorem path_aux {f : Ambient → ℝ} {a : ℝ} (ha : a = 3) {hn : 0 ≤ a}
    (v : ℝ → Sobolev.Hs a 2 ℂ)
    (hv : MeasurableScale.Slices 2 ((⇑Complex.ofRealCLM ∘ f) ∘ F.X w) []
      ((Sobolev.Hs.physical hn).restrictScalars ℝ) v) : F.C1Path w f := by
  subst a
  refine ⟨v,hv.smooth.of_le (by simp),fun s hs => ?_⟩
  exact ForcedStrip.Norms.represents_of_ae hn (hv.values s hs)

theorem path {f : Ambient → ℝ} (h : Rapid F w f) : F.C1Path w f := by
  obtain ⟨v,hv⟩ := (h.linear Complex.ofRealCLM).data.complex [] 3
  exact path_aux (by norm_num : ((3:ℕ):ℝ) = 3) (hn := Nat.cast_nonneg _) v hv

theorem profile {f : Ambient → ℝ} (h : Rapid F w f) {b : ℝ} (hb : b ≤ 3) :
    Profile (fun s => leafH F w s b f) := by
  obtain ⟨v,hv,he⟩ := path h
  have hc := (Sobolev.Hs.lower hb).continuous.comp_continuousOn hv.continuousOn
  have hh (s) (hs : s ∈ times 2) :
      leafH F w s b f = ‖(Sobolev.Hs.lower hb ∘ v) s‖ₑ :=
    ((he s hs).lower hb).size_eq
  refine ⟨(hc.aestronglyMeasurable (μ := volume) measurableSet_Icc).enorm.congr
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (hh s hs).symm),?_⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine lt_of_le_of_lt (iSup_le fun s => iSup_le fun hs => ?_) (ENNReal.ofReal_lt_top (r := M))
  dsimp only
  rw [hh s hs,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hM s hs)

theorem coordinate {A : Ambient → Ambient} (h : Rapid F w A) (i : Fin 3) :
    Rapid F w (Phase.coordinate A i) :=
  h.linear (EuclideanSpace.proj (𝕜 := ℝ) i)

theorem vector_mixed {A : Ambient → Ambient} (h : Rapid F w A) (p : ℝ≥0∞)
    {b : ℝ} (hb : b ≤ 3) :
    mixedComponents F w p b (Phase.coordinate A) < ⊤ :=
  (Profile.sum (U := fun i s => leafH F w s b (Phase.coordinate A i))
    (fun i => profile (coordinate h i) hb)).mixed p

theorem vector_horizontal {A : Ambient → Ambient} (h : Rapid F w A) (p : ℝ≥0∞)
    {b : ℝ} (hb : b ≤ 3) :
    horizontal F w p b (Phase.coordinate A) < ⊤ :=
  ENNReal.sum_lt_top.mpr fun i _ => (profile (coordinate h i) hb).mixed p

end Curvature.Initial.AngularFiniteness
