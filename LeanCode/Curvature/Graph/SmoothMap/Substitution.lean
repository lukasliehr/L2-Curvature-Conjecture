import Curvature.Graph.SmoothMap.Evaluation
import Curvature.Graph.SmoothMap.Taylor

/-!
# Smooth coefficient substitution

At each order the next coefficient is the derivative in the jet
variables, with the factor slot moved to the front. The isometric
flip of continuous linear maps preserves all derivative bounds.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}
namespace Row
set_option backward.isDefEq.respectTransparency false

variable {K : ℕ → ℝ} {r : Factor P E B} {j : Input P β E C}
    (b : Row P β V r G K) (hj : Admissible j U V R)

theorem slice_smooth {x : X} (hx : x ∈ P.D) : ContDiffOn ℝ ∞ (b.b x) V :=
  b.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hv => ⟨hx,hv⟩

set_option maxHeartbeats 450000 in
private theorem flip_size {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (f : J → B →L[ℝ] G) (v : J) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun v => (fderiv ℝ f v).flip) v‖ =
      ‖iteratedFDeriv ℝ (n+1) f v‖ := by
  have h := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := J)
    (F := J →L[ℝ] B →L[ℝ] G) (G := B →L[ℝ] J →L[ℝ] G)
    (ContinuousLinearMap.flipₗᵢ ℝ J B G) (fderiv ℝ f) v n
  have h' := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (n := n) (x := v)
  exact h.trans h'

set_option maxHeartbeats 500000 in
def next (ho : IsOpen V) : Row P β V r (Jet →L[ℝ] G) (fun n => K (n+1)) where
  b x v := (fderiv ℝ (b.b x) v).flip
  smooth := by
    let H : (X × Jet) → Jet → B →L[ℝ] G := fun z v => b.b z.1 v
    let S := (P.D : Set X) ×ˢ V
    have hs : IsOpen S := P.D.isOpen.prod ho
    intro z hz
    let T : (X × Jet) × Jet → X × Jet := fun y => (y.1.1,y.2)
    have hT : ContDiff ℝ ∞ T := by unfold T; fun_prop
    have hf : ContDiffAt ℝ ∞ (Function.uncurry H) (z,z.2) :=
      (b.smooth.comp hT.contDiffOn (mapsTo_preimage T S)).contDiffAt
        ((hs.preimage hT.continuous).mem_nhds (show (z,z.2) ∈ T ⁻¹' S from hz))
    exact ((ContinuousLinearMap.flipₗᵢ ℝ Jet B G).contDiff.contDiffAt.comp z
      (hf.fderiv contDiffAt_snd (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω)))).contDiffWithinAt
  nonneg n := b.nonneg _
  estimate n h := by
    obtain ⟨m,hm,hsize,hb⟩ := b.estimate (n+1) h
    refine ⟨m,hm,hsize,fun x hx z hz => ?_⟩
    exact (congrArg (· * ‖r.val h x‖) (flip_size (b.b x) z n)).trans_le (hb x hx z hz)

def value (j : Input P β E C) (z h : E) (x : X) := b.b x (j.e z x) (r.val h x)

include hj in
theorem value_mem {z : E} (hz : z ∈ U) (h : E) :
    P.Mem β 2 (b.value j z h) ∧
      P.size β 2 (b.value j z h) ≤ ENNReal.ofReal (K 0) * ‖h‖ₑ := by
  obtain ⟨m,hm,hsize,hb⟩ := b.estimate 0 h
  have hc : ContinuousOn (fun x => b.b x (j.e z x)) P.D :=
    b.smooth.continuousOn.comp (continuousOn_id.prodMk (j.e_cont z))
      fun x hx => ⟨hx,hj.permitted z hz x hx⟩
  have hmeas : AEStronglyMeasurable (b.value j z h) P.μ :=
    clm_measurable (hc.aestronglyMeasurable P.D.isOpen.measurableSet) (r.measurable h)
  have he : ∀ᵐ x ∂P.μ, ‖b.value j z h x‖ ≤ 1 * ‖m x‖ := by
    filter_upwards [ae_restrict_mem P.D.isOpen.measurableSet] with x hx
    have hh := hb x hx _ (hj.permitted z hz x hx)
    rw [norm_iteratedFDeriv_zero] at hh
    rw [one_mul]
    exact ((b.b x (j.e z x)).le_opNorm _).trans (hh.trans (le_abs_self _))
  have hs := dominated hmeas hm he
  rw [ENNReal.ofReal_one,one_mul] at hs
  exact ⟨hs.1,hs.2.trans hsize⟩

def evalFun (hj : Admissible j U V R) {z : E} (hz : z ∈ U) (h : E) :=
  Patch.ofMem (b.value_mem hj hz h).1

theorem evalFun_ae {z : E} (hz : z ∈ U) (h : E) :
    repr (b.evalFun hj hz h) =ᵐ[P.μ] b.value j z h := Patch.ofMem_ae _

def linear (hj : Admissible j U V R) {z : E} (hz : z ∈ U) : E →ₗ[ℝ] P.Arrays β G where
  toFun := b.evalFun hj hz
  map_add' u v := by
    refine represented_unique ((b.evalFun_ae hj hz _).trans (EventuallyEq.trans ?_
      (repr_add _ _).symm))
    filter_upwards [r.add u v,b.evalFun_ae hj hz u,b.evalFun_ae hj hz v] with x hx hu hv
    simp only [hu,hv,Pi.add_apply,value,hx,map_add]
  map_smul' t u := by
    refine represented_unique ((b.evalFun_ae hj hz _).trans (EventuallyEq.trans ?_
      (repr_smul _ _).symm))
    filter_upwards [r.smul t u,b.evalFun_ae hj hz u] with x hx hu
    simp only [hu,Pi.smul_apply,value,hx,map_smul,RingHom.id_apply]

theorem linear_bound {z : E} (hz : z ∈ U) (h : E) : ‖b.linear hj hz h‖ ≤ K 0 * ‖h‖ := by
  have hc := b.nonneg 0
  change ‖b.evalFun hj hz h‖ ≤ _
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_norm,Patch.enorm_eq _ (b.evalFun_ae hj hz h),
    ENNReal.ofReal_mul hc,ofReal_norm]
  exact (b.value_mem hj hz h).2

def substitute (hj : Admissible j U V R) (z : E) : E →L[ℝ] P.Arrays β G := by
  classical
  exact if hz : z ∈ U then (b.linear hj hz).mkContinuous (K 0) (b.linear_bound hj hz) else 0

theorem substitute_ae {z : E} (hz : z ∈ U) (h : E) :
    repr (b.substitute hj z h) =ᵐ[P.μ] b.value j z h := by
  rw [substitute,dif_pos hz]
  exact b.evalFun_ae hj hz h

theorem substitute_bound {z : E} (hz : z ∈ U) : ‖b.substitute hj z‖ ≤ K 0 := by
  rw [substitute,dif_pos hz]
  exact ContinuousLinearMap.opNorm_le_bound _ (b.nonneg _) (b.linear_bound hj hz)

end Row
end Curvature.Graph.SmoothMap
