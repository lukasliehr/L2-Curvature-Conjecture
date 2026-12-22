import Curvature.Sharp.Frame.Extension

/-!
# Lifting a contractive projection from a compact core

The pivot inclusion identifies every limit. Contractivity on the
graph core gives a continuous lift with the same bound, and projecting
any approximating sequence then gives density in the fixed subspace.
-/

open Filter Set TopologicalSpace
open scoped Topology
noncomputable section

namespace Curvature.Optical.Massive.Sums

variable {V Y Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (i : V →L[ℝ] Y) (P : Y →L[ℝ] Y)
    (a : Z → V) (b : Z → V)

theorem extension (hi : Function.Injective i)
    (ha : ∀ u, ∃ f : ℕ → Z, Tendsto (fun n => a (f n)) atTop (𝓝 u))
    (he : ∀ z, i (b z) = P (i (a z)))
    (hb : ∀ z, ‖b z‖ ≤ ‖a z‖)
    (hd : ∀ z w, ‖b z - b w‖ ≤ ‖a z - a w‖) :
    ∃ R : V →L[ℝ] V, (∀ v, i (R v) = P (i v)) ∧ ∀ v, ‖R v‖ ≤ ‖v‖ := by
  have hh (u : V) : ∃ v, i v = P (i u) ∧ ‖v‖ ≤ ‖u‖ := by
    obtain ⟨f,hf⟩ := ha u
    have hc : CauchySeq (fun n => b (f n)) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq ε hε
      refine ⟨N,fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      exact (hd _ _).trans_lt (by rw [← dist_eq_norm]; exact hN m hm n hn)
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨v,tendsto_nhds_unique ((i.continuous.tendsto _).comp hv)
      ((((P.comp i).continuous.tendsto _).comp hf).congr fun n => (he (f n)).symm),
      le_of_tendsto_of_tendsto' hv.norm hf.norm (fun n => hb (f n))⟩
  choose R hR hle using hh
  let L : V →ₗ[ℝ] V := {
    toFun := R
    map_add' u v := hi (by rw [hR,map_add,map_add,map_add,hR,hR])
    map_smul' c u := hi (by rw [hR,map_smul,map_smul,map_smul,hR,RingHom.id_apply]) }
  exact ⟨L.mkContinuous 1 (fun v => (hle v).trans_eq (one_mul _).symm),hR,hle⟩

theorem extension_of_sub [Sub Z] (hi : Function.Injective i)
    (ha : ∀ u, ∃ f : ℕ → Z, Tendsto (fun n => a (f n)) atTop (𝓝 u))
    (hsub : ∀ z w, a (z-w) = a z - a w)
    (he : ∀ z, i (b z) = P (i (a z)))
    (hb : ∀ z, ‖b z‖ ≤ ‖a z‖) :
    ∃ R : V →L[ℝ] V, (∀ v, i (R v) = P (i v)) ∧ ∀ v, ‖R v‖ ≤ ‖v‖ := by
  refine extension i P a b hi ha he hb ?_
  intro z w
  have h : b z - b w = b (z-w) := by
    apply hi
    rw [map_sub,he,he,he,hsub,map_sub,map_sub]
  rw [h,← hsub]
  exact hb _

theorem extension_sum {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] [Sub Z]
    (j : PiLp 2 H →L[ℝ] Y) (P : Y →L[ℝ] Y)
    (a b : Z → PiLp 2 H) (hi : Function.Injective j)
    (ha : ∀ u, ∃ f : ℕ → Z, Tendsto (fun n => a (f n)) atTop (𝓝 u))
    (hsub : ∀ z w, a (z-w) = a z - a w)
    (he : ∀ z, j (b z) = P (j (a z)))
    (hb : ∀ z, ‖b z‖ ≤ ‖a z‖) :
    ∃ R : PiLp 2 H →L[ℝ] PiLp 2 H,
      (∀ v, j (R v) = P (j v)) ∧ ∀ v, ‖R v‖ ≤ ‖v‖ :=
  extension_of_sub j P a b hi ha hsub he hb

end Curvature.Optical.Massive.Sums
