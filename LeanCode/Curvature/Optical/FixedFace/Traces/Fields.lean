import Curvature.Optical.FixedFace.Traces.Caps
import Curvature.Optical.FixedFace.Traces.Strip
import Curvature.Optical.Negative.Evolution

/-!
# Signed fields on an incoming face

For `st:fd109-3:face`. A field of the interior optical data is pulled back by `Φ` and read at the
caps through its limits. The chart expressions show that `b`, `Bb`, `δ`, `V log n`, `κ` and `k_P`
are smooth up to both caps. The remaining fields follow from `χ = (2n)⁻¹∂_tγ`,
`χ̄ = -χ - 2k_P`, `ζ = κ + d_P log b`, `κ̄ = κ - d_P log n` and the evolution of `q_b`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces.Face

open Sharp (X)
open RaySup (strip)
open Coarea (ExtendsAt)
open ClosedData (times includeInterior cylinder coords scalar)
open NormalFoliation (Data spaceL)
open Atlas (coefficients differential coefficients_apply)
open Chart (Form)
open Tensor (oneFormEquiv)
open scoped Curvature.NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {K S : ℝ}
    {a : Data (E := E) (times 0 S) M} (H : Face K S a) {z : ℝ × X}

/-- A scalar of the interior optical data on the face, with its limits at the caps. -/
def read (u : times 0 S × M → ℝ) : ℝ × X → ℝ := closed S fun z => u (H.pt z)

/-- The pullback of a covector field along the sections. -/
def pull₁ (F : Tensor.Field (ℝ × E) (times 0 S × M) 0 1) (z : ℝ × X) : X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((oneFormEquiv _ (F (H.pt z))).comp (H.interior.Z z).toLinearMap)

/-- The pullback of a bilinear form along the sections. -/
def pull₂ (F : Tensor.Field (ℝ × E) (times 0 S × M) 0 2) (z : ℝ × X) : Form X :=
  letI := tangent_finite 𝓘(ℝ,ℝ × E) (H.pt z)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((bilinear (F (H.pt z))).compl₁₂ (H.interior.Z z).toLinearMap (H.interior.Z z).toLinearMap))

/-- A covector field on the face, with its limits at the caps. -/
def read₁ (F : Tensor.Field (ℝ × E) (times 0 S × M) 0 1) : ℝ × X → X →L[ℝ] ℝ :=
  closed S (H.pull₁ F)

/-- A bilinear field on the face, with its limits at the caps. -/
def read₂ (F : Tensor.Field (ℝ × E) (times 0 S × M) 0 2) : ℝ × X → Form X :=
  closed S (H.pull₂ F)

theorem pull₁_apply (F : Tensor.Field (ℝ × E) (times 0 S × M) 0 1) (z : ℝ × X) (v : X) :
    H.pull₁ F z v = oneFormEquiv _ (F (H.pt z)) (H.interior.Z z v) := rfl

theorem pull₂_apply (F : Tensor.Field (ℝ × E) (times 0 S × M) 0 2) (z : ℝ × X) (v w : X) :
    letI := tangent_finite 𝓘(ℝ,ℝ × E) (H.pt z)
    H.pull₂ F z v w = bilinear (F (H.pt z)) (H.interior.Z z v) (H.interior.Z z w) := rfl

/-! ### The lapse and the section metric -/

theorem n_smooth : ContDiffOn ℝ ∞ H.n (strip S) := fun z hz =>
  (H.n_ext (chart_mem_maximalAtlas (H.x z)) hz (mem_chart_source E (H.x z))).regular hz

theorem gamma_smooth : ContDiffOn ℝ ∞ H.γ (strip S) := fun z hz => by
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  refine (((H.hc_ext hχ hz hx).bilinearComp (H.Zc_ext hχ hz hx) (H.Zc_ext hχ hz hx) hz
    ).congr_germ ?_).regular hz
  filter_upwards [self_mem_nhdsWithin,H.near hz hx] with w hw hw' using H.metric_c hχ hw' hw

theorem gamma_symm (hz : z ∈ strip S) (v w : X) : H.γ z v w = H.γ z w v := by
  have h (v w : X) : ContinuousOn (fun z => H.γ z v w) (strip S) :=
    ((H.gamma_smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn
  refine eqOn_strip H.time.1 (h v w) (h w v) (fun y hy => ?_) hz
  change H.γ y v w = H.γ y w v
  rw [γ,← H.gamma_inner hy]
  exact a.metric_symm _ _ _

theorem gamma_invertible (hz : z ∈ strip S) : (H.γ z).IsInvertible := by
  refine Chart.Form.invertible_of_injective fun w w' h => ?_
  by_contra hn
  have hp := H.gamma_pos hz (sub_ne_zero.mpr hn)
  have h0 : H.γ z (w-w') = 0 := by rw [map_sub,h,sub_self]
  rw [h0,zero_apply] at hp
  exact lt_irrefl _ hp

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun z => (H.γ z).inverse) (strip S) := fun z hz =>
  ((H.gamma_invertible hz).contDiffAt_map_inverse).comp_contDiffWithinAt z (H.gamma_smooth z hz)

/-! ### Fields with smooth chart expressions -/

theorem b_local : ∀ z ∈ strip S, ∃ g, ExtendsAt ∞ (strip S) z g ∧
    (fun w => H.optical.b (H.pt w)) =ᶠ[𝓝[openStrip S] z] g := by
  intro z hz
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  exact ⟨_,((H.pull_ext hχ hz hx (H.tu_at hχ hz hx)).inv hz (H.tu_neg hχ hz hx).ne).neg hz,
    (H.near_open hz hx).mono fun w hw => H.b_c hχ hw.1 hw.2⟩

theorem delta_c {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hz : z ∈ openStrip S) (hx : H.x z ∈ χ.source) :
    H.optical.delta (H.pt z) = H.kc χ z (H.Yc χ z) (H.Yc χ z) := by
  rw [← H.V_coords hχ hz hx]
  exact H.second_c hχ hz hx _ _

theorem delta_local : ∀ z ∈ strip S, ∃ g, ExtendsAt ∞ (strip S) z g ∧
    (fun w => H.optical.delta (H.pt w)) =ᶠ[𝓝[openStrip S] z] g := by
  intro z hz
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  exact ⟨_,((H.kc_ext hχ hz hx).clm_apply (H.Yc_ext hχ hz hx) hz).clm_apply
    (H.Yc_ext hχ hz hx) hz,(H.near_open hz hx).mono fun w hw => H.delta_c hχ hw.1 hw.2⟩

theorem q_local : ∀ z ∈ strip S, ∃ g, ExtendsAt ∞ (strip S) z g ∧
    (fun w => H.optical.q (H.pt w)) =ᶠ[𝓝[openStrip S] z] g := by
  intro z hz
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  exact ⟨_,H.qc_ext hχ hz hx,(H.near_open hz hx).mono fun w hw => H.q_c hχ hw.1 hw.2⟩

theorem Bb_local : ∀ z ∈ strip S, ∃ g, ExtendsAt ∞ (strip S) z g ∧
    (fun w => act H.optical.B H.optical.b (H.pt w)) =ᶠ[𝓝[openStrip S] z] g := by
  intro z hz
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  obtain ⟨b,hb,eb⟩ := H.b_local z hz
  obtain ⟨δ,hδ,eδ⟩ := H.delta_local z hz
  obtain ⟨q,hq,eq⟩ := H.q_local z hz
  have ht := H.pull_ext hχ hz hx (H.ttu_at hχ hz hx)
  refine ⟨fun w => 2 * (H.ttu _ (H.c _ w) * b w ^ 2) + b w * (δ w - q w),
    ((ht.pair hb).pair (hδ.pair hq)).smooth_comp
      (u := fun p : (ℝ × ℝ) × ℝ × ℝ => 2 * (p.1.1 * p.1.2 ^ 2) + p.1.2 * (p.2.1 - p.2.2)) hz
      ((contDiff_const.mul (contDiff_fst.fst.mul (contDiff_fst.snd.pow 2))).add
        (contDiff_fst.snd.mul (contDiff_snd.fst.sub contDiff_snd.snd))),?_⟩
  filter_upwards [H.near_open hz hx,eb,eδ,eq] with w hw h₁ h₂ h₃
  rw [H.Bb_c hχ hw.1 hw.2,H.optical.d_eq,h₁,h₂,h₃]

theorem kappa_local : ∀ z ∈ strip S, ∃ g, ExtendsAt ∞ (strip S) z g ∧
    H.pull₁ H.optical.kappa =ᶠ[𝓝[openStrip S] z] g := by
  intro z hz
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  refine ⟨_,((H.kc_ext hχ hz hx).clm_apply (H.Yc_ext hχ hz hx) hz).clm_comp
    (H.Zc_ext hχ hz hx) hz,(H.near_open hz hx).mono fun w hw => ?_⟩
  ext v
  rw [H.pull₁_apply]
  refine (H.optical.kappa_apply ⟨_,H.interior.mem hw.1 v⟩).trans ?_
  change _ = H.kc _ w (H.Yc _ w) (H.Zc _ w v)
  rw [← H.V_coords hχ hw.1 hw.2,← (H.Z_coords hχ hw.1 hw.2 v).2]
  exact H.second_c hχ hw.1 hw.2 _ _

theorem kP_local : ∀ z ∈ strip S, ∃ g, ExtendsAt ∞ (strip S) z g ∧
    H.pull₂ H.optical.kP =ᶠ[𝓝[openStrip S] z] g := by
  intro z hz
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  refine ⟨_,(H.kc_ext hχ hz hx).bilinearComp (H.Zc_ext hχ hz hx) (H.Zc_ext hχ hz hx) hz,
    (H.near_open hz hx).mono fun w hw => ?_⟩
  ext v v'
  rw [H.pull₂_apply]
  refine (H.optical.kP_apply ⟨_,H.interior.mem hw.1 v⟩ ⟨_,H.interior.mem hw.1 v'⟩).trans ?_
  change _ = H.kc _ w (H.Zc _ w v) (H.Zc _ w v')
  rw [← (H.Z_coords hχ hw.1 hw.2 v).2,← (H.Z_coords hχ hw.1 hw.2 v').2]
  exact H.second_c hχ hw.1 hw.2 _ _

theorem b_smooth : ContDiffOn ℝ ∞ (H.read H.optical.b) (strip S) :=
  closed_smooth H.time.1 H.b_local

theorem delta_smooth : ContDiffOn ℝ ∞ (H.read H.optical.delta) (strip S) :=
  closed_smooth H.time.1 H.delta_local

theorem q_smooth : ContDiffOn ℝ ∞ (H.read H.optical.q) (strip S) :=
  closed_smooth H.time.1 H.q_local

theorem Bb_smooth : ContDiffOn ℝ ∞ (H.read (act H.optical.B H.optical.b)) (strip S) :=
  closed_smooth H.time.1 H.Bb_local

theorem kappa_smooth : ContDiffOn ℝ ∞ (H.read₁ H.optical.kappa) (strip S) :=
  closed_smooth H.time.1 H.kappa_local

theorem kP_smooth : ContDiffOn ℝ ∞ (H.read₂ H.optical.kP) (strip S) :=
  closed_smooth H.time.1 H.kP_local

theorem b_inner (hz : z ∈ openStrip S) : H.read H.optical.b z = H.optical.b (H.pt z) :=
  closed_inner H.b_local hz

/-- `0 < b ≤ K` at every point of the face, including both caps. -/
theorem b_range (hz : z ∈ strip S) : H.read H.optical.b z ∈ Ioc 0 K := by
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) (H.x z)
  have hx := mem_chart_source E (H.x z)
  have ht := H.tu_le hχ hz hx
  have hn := H.tu_neg hχ hz hx
  have h : H.read H.optical.b z = -(H.tu _ (H.c _ z))⁻¹ :=
    closed_eq H.time.1 hz ((((H.pull_ext hχ hz hx (H.tu_at hχ hz hx)).inv hz hn.ne).neg hz
      ).regular hz).continuousWithinAt
      ((H.near_open hz hx).mono fun w hw => H.b_c hχ hw.1 hw.2)
  have hK : 0 < K := zero_lt_one.trans_le H.bound
  rw [h,← inv_neg]
  exact ⟨inv_pos.mpr (neg_pos.mpr hn),(inv_le_comm₀ (neg_pos.mpr hn) hK).mpr (by linarith)⟩

end Curvature.Optical.FixedFace.Traces.Face
