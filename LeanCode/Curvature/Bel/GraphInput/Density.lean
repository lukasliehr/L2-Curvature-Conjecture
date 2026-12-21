import Curvature.Bel.GraphInput.Weight
import Curvature.Geometry.Gram

/-!
# Flux on a common tangent hyperplane

At the points where the face differential annihilates the tangent
plane of the input graph, its value on the time axis is one. The
normal and the time axis are future timelike. Consequently the
positive part in the input integral keeps the entire normal flux.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.GraphInput

open Sobolev (axis)
open BoundaryAlgebra

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P) {p : ChartPoint}

theorem graph_causal (hp : p ∈ R.initial) : R.futureCausal p (R.T₀ p) := by
  have hn := R.graph.unit p (R.initial_subset hp)
  exact ⟨fun h => by rw [show R.graph.normal p = 0 from h,map_zero] at hn
                     norm_num at hn,
    hn.trans_le (by norm_num),R.graph.future p (R.initial_subset hp)⟩

theorem graph_pair (hp : p ∈ A.data.face c.graph)
    {B : ChartSpace →L[ℝ] ChartPoint} (hi : Function.Injective B)
    (ho : ∀ v, R.g p (R.T₀ p) (B v) = 0)
    (he : (fderiv ℝ (A.data.f c.graph) p).comp B = 0) :
    P p (R.T₀ p) = -R.g p (R.T₀ p) (1,0) * fderiv ℝ (A.data.f c.graph) p (R.current P p) := by
  let l := fderiv ℝ (A.data.f c.graph) p
  let N := R.T₀ p
  let X : ChartPoint := (1,0)
  let L := R.flat (A.face_O hp)
  have hc : p ∈ R.initial := ((A.face_graph ▸ hp : p ∈ c.D ∩ R.initial)).2
  have hu : L N N = -1 := R.graph.unit p (R.initial_subset hc)
  have hk : LinearMap.ker (L N) ≤ LinearMap.ker l.toLinearMap := by
    rw [← tangent_span (A.face_O hp) hu hi ho]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact DFunLike.congr_fun he (axis i)
  have hz (v : ChartPoint) : l v = -(L N v) * l N := by
    have hh : v + L N v • N ∈ LinearMap.ker (L N) := by
      rw [LinearMap.mem_ker,map_add,map_smul,hu,smul_eq_mul,mul_neg_one,add_neg_cancel]
    have hv : l (v + L N v • N) = 0 := LinearMap.mem_ker.mp (hk hh)
    rw [map_add,map_smul,smul_eq_mul] at hv
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left hv
  have ht : l X = 1 := by rw [show l X = _ from A.derivative_graph hp X]; simp [X]
  have hw : L N (R.current P p) = -P p N :=
    (R.symm (A.face_O hp) N _).trans (R.current_pair (A.face_O hp) P N)
  change P p N = -L N X * l (R.current P p)
  rw [hz,hw,neg_neg,mul_left_comm,← hz,ht,mul_one]

theorem graph_weight (hp : p ∈ R.O) (N : ChartPoint) (hu : R.g p N N = -1)
    (hf : R.g p N (R.T p) < 0) {B : ChartSpace →L[ℝ] ChartPoint} (hi : Function.Injective B)
    (ho : ∀ v, R.g p N (B v) = 0) :
    R.density p * |(proj.comp B).det| =
      -R.g p N (1,0) * weight (R.flat hp) N (fun i => B (axis i)) := by
  have hd : finrank ℝ ChartPoint = 4 := by
    simp [ChartPoint,ChartSpace,Sobolev.Domain,finrank_prod]
  rw [← weight_axis R hp B,weight_eq _ Region.basis.orientation hd,
    insertion_pairing _ _ N (1,0) N _ (tangent_span hp hu hi ho) hu,
    abs_mul,← weight_eq _ _ hd,R.flat_apply,abs_of_pos (neg_pos.mpr (negative_time hp hu hf))]

local notation "I" => R.graph.I
local notation "I₄" => 𝓘(ℝ,ChartPoint)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Γ" => R.graph.points
local notation "j" => (Subtype.val : Γ → ChartPoint)

theorem graph_density (hpos : ∀ p ∈ R.O, ∀ X, R.futureCausal p X → 0 ≤ P p X)
    (C : MetricCoordinates I Γ) (x : ChartSpace) (hx : x ∈ C.source) :
    let q := C.toFun x
    let B : ChartSpace →L[ℝ] ChartPoint := (mfderiv I I₄ j q).comp (C.paramD x)
    q.val ∈ A.data.face c.graph → (fderiv ℝ (A.data.f c.graph) q.val).comp B = 0 →
    P q.val (R.T₀ q.val) *
      C.density e (inducedField I I₄ j (Region.ambientForm R.g)) x =
        |(proj.comp B).det| * max (A.data.action c.graph A.V q.val) 0 := by
  intro q B hq he
  let N := R.T₀ q
  let L := R.flat (A.face_O hq)
  let D := C.form (inducedField I I₄ j (Region.ambientForm R.g)) x
  have hi : Function.Injective B := (R.graph.immersion q).comp (C.paramD_injective hx)
  have ho : ∀ v, R.g q N (B v) = 0 := fun _ => R.graph.perpendicular q _
  have hu : R.g q N N = -1 := R.graph.unit q q.property
  have hf : R.g q N (R.T q) < 0 := R.graph.future q q.property
  have hc : q.val ∈ R.initial := ((A.face_graph ▸ hq : q.val ∈ c.D ∩ R.initial)).2
  have hn := negative_time (A.face_O hq) hu hf
  have hm : 0 < (Chart.gram D (e).toBasis).det :=
    gram_det_positive (e).toBasis D.toBilinForm
      (fun _ _ => R.graph.spacelike.symm _ _ _)
      (fun _ h => R.graph.spacelike.positive _ _ ((map_ne_zero_iff _ (C.paramD_injective hx)).mpr h))
  have hg : Chart.gram D (e).toBasis =
      Matrix.of (fun i k => L (B (axis i)) (B (axis k))) := by
    ext i k
    simp only [Chart.gram_apply,Matrix.of_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply,axis]
    rfl
  have ha := graph_weight (A.face_O hq) N hu hf hi ho
  have hD : C.density e (inducedField I I₄ j (Region.ambientForm R.g)) x =
      weight L N (fun i => B (axis i)) := by
    change Real.sqrt |(Chart.gram D (e).toBasis).det| = _
    rw [abs_of_pos hm,hg,weight_spacelike L _ _ hu (fun _ => ho _) (hg ▸ hm.le)]
  have hp := graph_pair A hq hi ho he
  have h₀ := hpos _ (A.face_O hq) _ (graph_causal hc)
  rw [hp] at h₀
  have hz := nonneg_of_mul_nonneg_right h₀ (neg_pos.mpr hn)
  rw [hD,hp,Cuts.Data.action,A.weighted _ (A.face_subset hq),map_smul,smul_eq_mul,
    max_eq_left (mul_nonneg (R.density_pos (A.face_O hq)).le hz),← mul_assoc,
    mul_comm _ (R.density _),ha]
  ring

end Curvature.Bel.GraphInput
