import Curvature.Strategy.NormalGraph.Parametrization
import Curvature.Terminal.Collar.Window

/-!
# The identity product of the interval product

For `st:fd198-1:attach-collar`. When the normal velocity of real time is the unit time tangent,
the map `(v,p) ↦ (v,p)` is a normal product of `K × N` with its real time. All its local
representatives extend smoothly over the included ends.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.Collar

open Harmonic (X)
open Optical.ReferenceCut (local_inverse_invertible)
open ShiftedMetric (dv dv_timeVector model timeVector val_smooth)
open Time (halfModel)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "S₃" => 𝓘(ℝ,X)

variable {K : Time.Domain} {N : Type*} [TopologicalSpace N] [ChartedSpace X N]

open Classical in
/-- The identity product, with a fixed value of the time off the interval. -/
def points (a : K) (z : ℝ × N) : K × N := (if h : z.1 ∈ K.carrier then ⟨z.1,h⟩ else a,z.2)

omit [TopologicalSpace N] [ChartedSpace X N] in
theorem points_mem (a : K) {s : ℝ} (hs : s ∈ K.carrier) (x : N) :
    points a (s,x) = ((⟨s,hs⟩ : K),x) := by
  rw [points,dif_pos hs]

omit [TopologicalSpace N] [ChartedSpace X N] in
theorem points_coe (a : K) (z : K × N) : points a (z.1.val,z.2) = z := points_mem a z.1.property _

omit [TopologicalSpace N] [ChartedSpace X N] in
theorem leaf_points (a s : K) : NormalLapse.leaf (points a : ℝ × N → K × N) s.val = slice s :=
  funext fun x => points_mem a s.property x

variable [IsManifold S₃ ∞ N]

/-- The time curve of a label in a chart. -/
private theorem time_chart {b : K × N} {s : K} {x : N}
    (hb : (s,x) ∈ (extChartAt model b).source) :
    chartD model b (s,x) (timeVector s,(0 : TangentSpace S₃ x)) =
      ((K.preferred b.1).timeTangent,(0:X)) := by
  let B := K.preferred b.1
  let k : ℝ → ℝ × X := fun r => (B.into r,extChartAt S₃ b.2 x)
  let c : K → K × N := fun r => (r,x)
  have hk : HasDerivAt k (B.timeTangent,(0:X)) s.val :=
    (B.into_deriv s.val).prodMk (hasDerivAt_const _ _)
  have hc : MDifferentiableAt halfModel model c s :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hc' : mfderiv halfModel model c s (timeVector s) =
      (timeVector s,(0 : TangentSpace S₃ x)) := by
    have hd := mfderiv_prodMk (I := halfModel) (I' := halfModel) (I'' := S₃)
      (mdifferentiableAt_id (x := s)) (mdifferentiableAt_const (c := x) (x := s))
    rw [mfderiv_const,mfderiv_id] at hd
    exact DFunLike.congr_fun hd _
  have he : MDifferentiableAt model 𝓘(ℝ,ℝ × X) (extChartAt model b) (c s) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source model])
  have hs := ((chart_source b (s,x)).mp hb).1
  have heq : extChartAt model b ∘ c =ᶠ[𝓝 s] k ∘ (Subtype.val : K → ℝ) := by
    filter_upwards [(isOpen_extChartAt_source (I := halfModel) b.1).mem_nhds hs] with r hr
    rw [Function.comp_apply,chart_apply]
    exact Prod.ext (K.coordinate b.1 r hr) rfl
  have h₁ := heq.mfderiv_eq (I := halfModel) (I' := 𝓘(ℝ,ℝ × X))
  rw [mfderiv_comp s he hc,mfderiv_comp s hk.differentiableAt.mdifferentiableAt
    ((val_smooth (J := K)).mdifferentiable (by simp) s),mfderiv_eq_fderiv] at h₁
  have h₂ := DFunLike.congr_fun h₁ (timeVector s)
  refine ((congrArg (chartD model b (s,x)) hc').symm.trans h₂).trans ?_
  change fderiv ℝ k s.val (dv s (timeVector s)) = _
  rw [dv_timeVector]
  exact hk.hasFDerivAt.fderiv ▸ one_smul ℝ _

omit [IsManifold S₃ ∞ N] in
private theorem transition_smooth {χ ξ : OpenPartialHomeomorph N X}
    (hχ : χ ∈ maximalAtlas S₃ ∞ N) (hξ : ξ ∈ maximalAtlas S₃ ∞ N) :
    ContDiffOn ℝ ∞ (χ.symm.trans ξ) (χ.symm.trans ξ).source :=
  ((contMDiffOn_of_mem_maximalAtlas hξ).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono fun _ h => h.1) fun _ h => h.2).contDiffOn

omit [IsManifold S₃ ∞ N] in
private theorem transition_invertible {χ ξ : OpenPartialHomeomorph N X}
    (hχ : χ ∈ maximalAtlas S₃ ∞ N) (hξ : ξ ∈ maximalAtlas S₃ ∞ N) {y : X}
    (hy : y ∈ (χ.symm.trans ξ).source) : (fderiv ℝ (χ.symm.trans ξ) y).IsInvertible := by
  let T := χ.symm.trans ξ
  have h₁ := (transition_smooth hχ hξ).contDiffAt (T.open_source.mem_nhds hy)
  have h₂ : ContDiffAt ℝ ∞ T.symm (T y) := by
    have h := transition_smooth hξ hχ
    have he : ξ.symm.trans χ = T.symm := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
    rw [he] at h
    exact h.contDiffAt (T.symm.open_source.mem_nhds (T.map_source hy))
  exact local_inverse_invertible (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
    (T.left_inv hy) (T.eventually_left_inverse hy) (T.eventually_right_inverse' hy)

/-- The representatives of the identity product in a label chart and a chart of the product. -/
private theorem points_rep (a : K) {χ : OpenPartialHomeomorph N X}
    (hχ : χ ∈ maximalAtlas S₃ ∞ N) {s : ℝ} (hs : s ∈ K.carrier) {x : N} (hx : x ∈ χ.source)
    {b : K × N} (hb : points a (s,x) ∈ (extChartAt model b).source) :
    ∃ R : NormalLapse.Rep model K (points a) χ b, (s,χ x) ∈ R.D := by
  let B := K.preferred b.1
  let ξ := chartAt X b.2
  let T := χ.symm.trans ξ
  have hξ : ξ ∈ maximalAtlas S₃ ∞ N := chart_mem_maximalAtlas _
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp B.open_source
  have hs₁ (r : K) : r ∈ (extChartAt halfModel b.1).source ↔ r.val ∈ V := by
    rw [extChartAt_source]
    change r ∈ B.source ↔ _
    rw [← he]
    rfl
  have hs₂ (y : N) (hy : y ∈ χ.source) : y ∈ (extChartAt S₃ b.2).source ↔ χ y ∈ T.source := by
    rw [extChartAt_source]
    change y ∈ ξ.source ↔ χ y ∈ χ.target ∧ χ.symm (χ y) ∈ ξ.source
    rw [χ.left_inv hy]
    exact ⟨fun h => ⟨χ.map_source hy,h⟩,fun h => h.2⟩
  have hsrc (r : ℝ) (hr : r ∈ K.carrier) (y : N) (hy : y ∈ χ.source) :
      points a (r,y) ∈ (extChartAt model b).source ↔ (r,χ y) ∈ V ×ˢ T.source := by
    rw [points_mem a hr,chart_source]
    exact and_congr (hs₁ ⟨r,hr⟩) (hs₂ y hy)
  have hT := transition_smooth hχ hξ
  refine ⟨⟨V ×ˢ T.source,Prod.map B.into T,hV.prod T.open_source,
    B.into_smooth.contDiffOn.prodMap hT,fun r hr y hy h => (hsrc r hr y hy).mpr h,
    fun r hr y hy h => ?_,fun z hz => ?_⟩,(hsrc s hs x hx).mp hb⟩
  · have hm := (hs₁ ⟨r,hr⟩).mpr h.1
    rw [points_mem a hr,chart_apply]
    refine Prod.ext (K.coordinate b.1 ⟨r,hr⟩ hm).symm ?_
    change ξ (χ.symm (χ y)) = ξ y
    rw [χ.left_inv hy]
  · obtain ⟨L₁,h₁⟩ := Optical.NormalizedPhase.fderiv_invertible
      (B.into_smooth.differentiable (by simp)) (B.out_smooth.differentiable (by simp))
      B.out_into B.into_out z.1
    obtain ⟨L₂,h₂⟩ := transition_invertible hχ hξ hz.2.2
    have hd₁ := (B.into_smooth.differentiable (by simp) z.1).hasFDerivAt
    have hd₂ := ((hT.contDiffAt (T.open_source.mem_nhds hz.2.2)).differentiableAt
      (by simp)).hasFDerivAt
    rw [← h₁] at hd₁
    rw [← h₂] at hd₂
    refine ⟨L₁.prodCongr L₂,?_⟩
    exact (HasFDerivAt.prodMap z hd₁ hd₂).fderiv.symm

variable {G : BilinearField model (K × N)}

/-- The identity product is a normal product when the normal velocity is the time tangent. -/
theorem identity_product (hG : IsLorentzian model G)
    (ht : ∀ z, clockSquare model G (clock K N) z < 0)
    (hv : ∀ z, normalVelocity model G (clock K N) z = (timeVector z.1,(0 : TangentSpace S₃ z.2)))
    (a : K) : NormalLapse.Product (V := X) model G K (clock K N) (points a) where
  dimension := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  spatial := finrank_euclideanSpace_fin
  metric := hG
  atlas := transitions
  clock := clock_smooth
  timelike := ht
  embedding := by
    rw [show (fun z : K × N => points a (z.1.val,z.2)) = id from funext (points_coe a)]
    exact Topology.IsEmbedding.id
  onto z := ⟨z,points_coe a z⟩
  level s hs x := by
    rw [points_mem a hs]
    rfl
  chart χ hχ s hs x hx b hb := points_rep a hχ hs hx hb
  velocity s hs x b hb := by
    rw [points_mem a hs] at hb ⊢
    rw [hv]
    have hc := time_chart (K := K) (N := N) hb
    refine HasDerivWithinAt.congr_deriv ?_ hc.symm
    let B := K.preferred b.1
    have hk : HasDerivAt (fun r => (B.into r,extChartAt S₃ b.2 x)) (B.timeTangent,(0:X)) s :=
      (B.into_deriv s).prodMk (hasDerivAt_const _ _)
    obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp B.open_source
    have hs₁ (r : K) : r ∈ (extChartAt halfModel b.1).source ↔ r.val ∈ V := by
      rw [extChartAt_source]
      change r ∈ B.source ↔ _
      rw [← he]
      rfl
    have hsV : s ∈ V := (hs₁ ⟨s,hs⟩).mp ((chart_source b _).mp hb).1
    refine hk.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hs
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hsV)] with r hr hrV
    rw [points_mem a hr,chart_apply]
    exact Prod.ext (K.coordinate b.1 ⟨r,hr⟩ ((hs₁ ⟨r,hr⟩).mpr hrV)) rfl

/-- The identity product as a normal parametrization. -/
theorem identity_parametrization (hG : IsLorentzian model G)
    (ht : ∀ z, clockSquare model G (clock K N) z < 0)
    (hv : ∀ z, normalVelocity model G (clock K N) z = (timeVector z.1,(0 : TangentSpace S₃ z.2)))
    (a : K) : Temporal.Parametrization model G K (clock K N) (points a) :=
  Strategy.NormalGraph.parametrization (identity_product hG ht hv a)

end Curvature.Terminal.Collar
