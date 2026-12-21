import Curvature.Graph.Labels.Compact.Restriction
import Curvature.Graph.ExactH.Basic
import Curvature.Weighted.Locality

/-!
# Compactly supported weak jets in Euclidean coordinates

Step 1 of `st:fd030-3:heights`: the zero extension has the same
ordered derivatives, extended by zero. Local fourth integrability on
the given compact set suffices, even for an unbounded ambient domain.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Compact
open Weighted (LocalSobolev derivative JetIndex Region vol)
open Sobolev (axis)
open Mixed (unitIndex)
open Labels.Compact (length)
open Extension.Ball.Density (eLpNorm_gradient_le_sum)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false


variable {Ω : Region} {w : X → ℝ} {D : X → Slope} {H : X → Hess} {K : Set X}

theorem local_two (hw : WeakTwo Ω 4 w D H) : LocalSobolev Ω 2 w := by
  apply localW2_two.mp
  intro α hα
  obtain ⟨f,hf,hd⟩ := hw.localW2 α hα
  exact ⟨f,hf.mono_exponent (by norm_num),hd⟩

theorem slot_le (hw : WeakTwo Ω 4 w D H) (a : JetIndex 2) :
    eLpNorm (derivative Ω a.val w) 4 (vol Ω) ≤
      eLpNorm w 4 (vol Ω) + eLpNorm D 4 (vol Ω) + eLpNorm H 4 (vol Ω) := by
  have hh (L : Slope) (i : Fin 3) : ‖L (axis i)‖ ≤ ‖L‖ :=
    by simpa only [Sobolev.norm_axis,mul_one] using L.le_opNorm (axis i)
  rcases order_two_cases (Weighted.mem_indices.mp a.property) with hd|⟨j,hd⟩|⟨j,k,hd⟩
  · rw [hd,Weighted.derivative_zero]
    exact le_self_add.trans le_self_add
  · have he := (hw.localW2.weakTwo.toWeakOne.unique hw.toWeakOne)
    have h : derivative Ω (unitIndex j) w =ᵐ[vol Ω] fun x => D x (axis j) := by
      filter_upwards [he] with x hx
      rw [← first_axis,hx]
    rw [hd,eLpNorm_congr_ae h]
    exact (eLpNorm_mono (f := fun x => D x (axis j)) (g := D)
      (fun x => hh _ _)).trans (le_add_self.trans le_self_add)
  · have he := Weighted.derivative_unique ((hw.hessian j k).perm (second_directions j k).symm)
    rw [hd,eLpNorm_congr_ae he]
    have hb (x : X) : ‖H x (axis j) (axis k)‖ ≤ ‖H x‖ := by
      refine (hh _ _).trans ?_
      simpa only [Sobolev.norm_axis,mul_one] using (H x).le_opNorm (axis j)
    exact (eLpNorm_mono (f := fun x => H x (axis j) (axis k)) (g := H) hb).trans le_add_self

theorem supported_partial {f : X → ℝ} (hf : LocalSobolev ⊤ 2 f) (hK : IsClosed K)
    (hz : ∀ x ∉ K, f x = 0) (a : JetIndex 2) :
    derivative ⊤ a.val f =ᵐ[volume] K.indicator (derivative ⊤ a.val f) := by
  let V : Region := ⟨Kᶜ,hK.isOpen_compl⟩
  have hh : f =ᵐ[vol V] 0 := (ae_restrict_mem V.isOpen.measurableSet).mono fun x hx => hz x hx
  have he := hf.vanish (le_top : V ≤ ⊤) hh (Weighted.mem_indices.mp a.property)
  filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).mp he] with x hx
  by_cases hm : x ∈ K
  · exact (indicator_of_mem hm _).symm
  · exact (hx hm).trans (indicator_of_notMem hm _).symm

theorem global (hw : WeakTwo Ω 4 w D H) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hz : ∀ x ∈ Ω, x ∉ K → w x = 0) :
    let f := (Ω : Set X).indicator w
    LocalSobolev ⊤ 2 f ∧ weakSize ⊤ 4 f univ < ⊤ ∧
      weakSize ⊤ 4 f univ ≤ (∑ _ : JetIndex 2, (1:ℝ≥0∞)) *
        (eLpNorm w 4 (vol Ω) + eLpNorm D 4 (vol Ω) + eLpNorm H 4 (vol Ω)) := by
  let f := (Ω : Set X).indicator w
  have h₀ : w =ᵐ[volume.restrict ((Ω : Set X) \ K)] 0 :=
    (ae_restrict_mem (Ω.isOpen.measurableSet.diff hk.measurableSet)).mono
      fun x hx => hz x hx.1 hx.2
  have hf := (local_two hw).extend_closed hk.isClosed hs h₀
  have he (a : JetIndex 2) := (local_two hw).derivative_extend_closed hk.isClosed hs h₀
    (Weighted.mem_indices.mp a.property)
  have he' : weakSize ⊤ 4 f univ = weakSize Ω 4 w K := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hh (x : X) (hx : x ∉ K) : f x = 0 := by
      by_cases hm : x ∈ Ω
      · exact (indicator_of_mem hm _).trans (hz x hm hx)
      · exact indicator_of_notMem hm _
    rw [Measure.restrict_univ,eLpNorm_congr_ae (supported_partial hf hk.isClosed hh a),
      eLpNorm_indicator_eq_eLpNorm_restrict hk.measurableSet]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hk.measurableSet,ae_restrict_of_ae (he a)] with x hx hxe
    exact hxe.trans (indicator_of_mem (hs hx) _)
  refine ⟨hf,he'.trans_lt (hw.localW2.size_lt_top hs hk),?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [one_mul,Measure.restrict_univ,eLpNorm_congr_ae (he a),
    eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet]
  exact slot_le hw a

end Curvature.Graph.Heights.Compact
