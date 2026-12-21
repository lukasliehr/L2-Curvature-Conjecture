import Curvature.Initial.ForcedStrip.Trace.Pairing

/-!
# Trace on the strong graph curves

Lemma `st:fe062-2:graph-trace`. The curve supplies an order-three
class for each slice. Bounded evaluation identifies its velocity
with the pointwise derivative, including on both faces. The
order-zero norm is the physical L² norm by Plancherel.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.ForcedStrip.Trace
open Parabolic.Graph (Plane)
open Sobolev (Hs)
open PlanarHeat (I measure l2 mem)
open Norms (Horizontal Represents)
attribute [local instance 50] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536

private theorem threshold : ((2:ℕ):ℝ)/2 < 3 := by norm_num

def eval (x : Plane) : Strong →L[ℝ] ℂ := by
  let L : Strong →ₗ[ℂ] ℂ := {
    toFun p := p.representative x
    map_add' p q := by
      have hh : p.representative + q.representative = (p+q).representative := by
        apply Hs.representative_unique threshold _ (hs₀ := by norm_num)
          ((Hs.representative_continuous threshold p).add (Hs.representative_continuous threshold q))
        rw [map_add]
        exact ((Hs.representative_ae threshold p _).add
          (Hs.representative_ae threshold q _)).trans (Lp.coeFn_add _ _).symm
      exact congrFun hh.symm x
    map_smul' c p := by
      have hh : c • p.representative = (c • p).representative := by
        apply Hs.representative_unique threshold _ (hs₀ := by norm_num)
          ((Hs.representative_continuous threshold p).const_smul c)
        rw [map_smul]
        exact ((Hs.representative_ae threshold p _).const_smul c).trans (Lp.coeFn_smul c _).symm
      exact congrFun hh.symm x }
  exact (L.mkContinuous (Sobolev.embeddingConstant 2 3).toReal
    fun p => Hs.representative_bound threshold p x).restrictScalars ℝ

theorem representative {z : Plane → ℂ} {p : Strong} (hc : Continuous z) (hp : Represents z p) :
    z = p.representative := by
  apply Hs.representative_unique threshold p (hs₀ := by norm_num) hc
  exact (Norms.physical (hp.lower (by norm_num : (0:ℝ) ≤ 3))).symm

theorem graph_trace {z : ℝ → Plane → ℂ} {p : ℝ → Strong}
    (hz : ∀ s ∈ I 2, Continuous (z s)) (hr : ∀ s ∈ I 2, Represents (z s) (p s))
    (hc : ContDiffOn ℝ 1 p (I 2)) (h₀ : ∀ y, z (-2) y = 0) :
    let v := derivWithin p (I 2)
    let A := l2 2 (high ∘ p)
    let B := l2 2 (low ∘ v)
    MemLp (high ∘ p) 2 (measure 2) ∧ MemLp (low ∘ v) 2 (measure 2) ∧
    (∀ s ∈ I 2, ∀ y, HasDerivWithinAt (fun t => z t y) ((v s).representative y) (I 2) s) ∧
    (∀ s ∈ I 2, ‖base (p s)‖ = (eLpNorm (z s) 2 volume).toReal) ∧
    (⨆ s : I 2, ‖middle (p s)‖^2) ≤ 2 * A * B ∧
    l2 2 (base ∘ p) ≤ 2 * √2 * B := by
  intro v A B
  have hh := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc
    (by norm_num : (-2:ℝ) < 2))).mp hc
  have hp := hc.continuousOn
  have hv : ContinuousOn v (I 2) := hh.2
  have hd : ∀ s ∈ I 2, HasDerivWithinAt p (v s) (I 2) s :=
    fun s hs => (hh.1 s hs).hasDerivWithinAt
  have hstart : (-2:ℝ) ∈ I 2 := left_mem_Icc.mpr (by norm_num)
  have he : p (-2) = 0 := by
    apply Hs.physical_injective (by norm_num : (0:ℝ) ≤ 3)
    rw [map_zero]
    apply Lp.ext
    refine (Hs.representative_ae threshold _ _).symm.trans ?_
    rw [← representative (hz _ hstart) (hr _ hstart)]
    exact EventuallyEq.trans (.of_forall h₀) (Lp.coeFn_zero _ _ _).symm
  refine ⟨mem (high.continuous.comp_continuousOn hp),mem (low.continuous.comp_continuousOn hv),
    ?_,?_,trace_bound hp hv hd he,second_bound hp hv hd he⟩
  · intro s hs y
    exact ((eval y).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)).congr_of_mem
      (fun t ht => congrFun (representative (hz t ht) (hr t ht)) y) hs
  · intro s hs
    have hh := Norms.physical ((hr s hs).lower (by norm_num : (0:ℝ) ≤ 3))
    rw [← eLpNorm_congr_ae hh,← Lp.norm_def,LinearIsometryEquiv.norm_map]
    rfl

end Curvature.Initial.ForcedStrip.Trace
