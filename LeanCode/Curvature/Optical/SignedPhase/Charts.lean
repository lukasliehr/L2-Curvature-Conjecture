import Curvature.Geometry.NormalLapse.JointChart
import Curvature.Optical.ShortNull.Leaf
import Curvature.Optical.ShortNull.Slab.Basic
import Curvature.Optical.SignedPhase.Basic

/-!
# Uniform charts of a signed optical family

Theorem `st:short-null:fixed:charts` with the constant `D = 9K⁶`. The inverse of the optical map of
a slice is comparable with the Euclidean metric. The time and the optical coordinates have a joint
inverse which is smooth up to the time faces, and its restriction to a level of the phase over
`[r,s]` is the transported chart of the null hypersurface. Its velocity is `nℓ`, since `nℓ` has unit
time component and annihilates the optical coordinates.
-/

open Filter Set Module Manifold IsManifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.FixedPhase

open Angular (Sphere planeAt)
open Dispersive (Target targetBasis)
open Heat.Plane (X)
open ShortNull (Strip)

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace V N]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {F : ℝ × N → M} {σ : ℝ}
    {u : M × Sphere → ℝ} {t₀ t₁ K : ℝ}
    (h : FixedPhase (V := V) I g J t P j o F σ u t₀ t₁ K)
    (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ))

local notation "S" => 𝓘(ℝ,V)
local notation "𝓒" => 𝓘(ℝ,ℝ × X)

include h

theorem one_le_const : 1 ≤ 9*K^6 := by
  have := one_le_pow₀ (n := 6) h.one_le
  linarith

/-- The point of the slab with given time and optical coordinates. -/
def point (z : ℝ × (Fin 3 → ℝ)) : M := by
  classical
  exact Classical.choose (h.exists_point θ e
    (show (if hz : z.1 ∈ J.carrier then (⟨z.1,hz⟩ : J) else Classical.arbitrary J).val ∈ J.carrier
      from Subtype.property _) z.2)

theorem point_spec {z : ℝ × (Fin 3 → ℝ)} (hz : z.1 ∈ J.carrier) :
    t (h.point θ e z) = z.1 ∧ ∀ i, opticalCoordinate u θ e i (h.point θ e z) = z.2 i := by
  classical
  have hs := Classical.choose_spec (h.exists_point θ e
    (show (if hz : z.1 ∈ J.carrier then (⟨z.1,hz⟩ : J) else Classical.arbitrary J).val ∈ J.carrier
      from Subtype.property _) z.2)
  refine ⟨hs.1.trans ?_,hs.2⟩
  rw [dif_pos hz]

theorem point_eq {z : ℝ × (Fin 3 → ℝ)} {p : M} (ht : t p = z.1)
    (hu : ∀ i, opticalCoordinate u θ e i p = z.2 i) : h.point θ e z = p := by
  have hz : z.1 ∈ J.carrier := ht ▸ h.slab.values p
  exact h.unique θ e ((h.point_spec θ e hz).1.trans ht.symm) fun i =>
    ((h.point_spec θ e hz).2 i).trans (hu i).symm

/-- Step 2 of `st:short-null:fixed:charts`. The joint inverse has a smooth open extension at every
time, including the faces. -/
theorem joint_extension [IsManifold S ∞ N] {z : ℝ × (Fin 3 → ℝ)} (hz : z.1 ∈ J.carrier) {a : M}
    (ha : h.point θ e z ∈ (extChartAt I a).source) :
    ∃ (G : ℝ × (Fin 3 → ℝ) → E) (D : Set (ℝ × (Fin 3 → ℝ))), IsOpen D ∧ z ∈ D ∧
      ContDiffOn ℝ ∞ G D ∧ ∀ w ∈ D, w.1 ∈ J.carrier →
        h.point θ e w ∈ (extChartAt I a).source ∧ G w = extChartAt I a (h.point θ e w) := by
  obtain ⟨G,D,ho,hm,hs,hG⟩ := h.product.joint_inverse (h.smooth_coordinate θ e)
    (h.separated θ e) ha
  have he : (t (h.point θ e z),fun i => opticalCoordinate u θ e i (h.point θ e z)) = z :=
    Prod.ext (h.point_spec θ e hz).1 (funext (h.point_spec θ e hz).2)
  rw [he] at hm
  refine ⟨G,D,ho,hm,hs,fun w hw hJ => ?_⟩
  obtain ⟨q,hq,ht,hu,hg⟩ := hG w hw hJ
  rw [h.point_eq θ e ht hu]
  exact ⟨hq,hg⟩

/-- The coordinates `(v,y)` on a level of the phase. -/
def label (v : ℝ) (z : ℝ × X) : ℝ × (Fin 3 → ℝ) := (z.1,Fin.cons v z.2)

omit h in
theorem label_smooth (v : ℝ) : ContDiff ℝ ∞ (label v) := by
  refine contDiff_fst.prodMk (contDiff_pi.mpr fun i => ?_)
  refine Fin.cases contDiff_const (fun i => ?_) i
  exact (EuclideanSpace.proj (𝕜 := ℝ) i : X →L[ℝ] ℝ).contDiff.comp contDiff_snd

/-- The chart `Ψ(t,y) = Q_{t,ω}⁻¹(v,y)` of a level of the phase. -/
def chart (v : ℝ) (z : ℝ × X) : M := h.point θ e (label v z)

/-- The chart is the inverse of the optical map at the point `(v,y)`. -/
theorem chart_eq (v : ℝ) (r : J) (y : X) {f : P r ≃ₘ^∞⟮𝓘(ℝ,V),𝓘(ℝ,Target θ)⟯ Target θ}
    (hf : ⇑f = opticalMap j u r θ) :
    h.chart θ e v (r,y) = j r (f.symm (WithLp.toLp 2 (v,e.repr.symm y))) := by
  refine h.point_eq θ e (h.slab.level _ _) fun i => ?_
  rw [← opticalMap_repr,← hf,f.apply_symm_apply]
  refine Fin.cases (Dispersive.target_zero e _) (fun i => ?_) i
  rw [Dispersive.target_succ]
  change e.repr (e.repr.symm y) i = y i
  rw [e.repr.apply_symm_apply]

variable {v r s : ℝ} (hs : Icc r s ⊆ J.carrier) {z : ℝ × X}

theorem chart_time (hz : z.1 ∈ J.carrier) : t (h.chart θ e v z) = z.1 :=
  (h.point_spec θ e (z := label v z) hz).1

theorem chart_coordinate (hz : z.1 ∈ J.carrier) (i : Fin 3) :
    opticalCoordinate u θ e i (h.chart θ e v z) = (Fin.cons v z.2 : Fin 3 → ℝ) i :=
  (h.point_spec θ e (z := label v z) hz).2 i

/-- The time and the angular derivatives are the inverse of the chart. -/
def inverse (_h : FixedPhase (V := V) I g J t P j o F σ u t₀ t₁ K) (p : M) : ℝ × X :=
  (t p,WithLp.toLp 2 fun i => opticalCoordinate u θ e i.succ p)

theorem inverse_continuous : Continuous (h.inverse θ e) := by
  refine (Coarea.scalar_contMDiff h.slab.smooth_clock).continuous.prodMk
    ((PiLp.continuous_toLp 2 _).comp ?_)
  exact continuous_pi fun i => (Coarea.scalar_contMDiff (h.smooth_coordinate θ e i.succ)).continuous

theorem inverse_chart (hz : z.1 ∈ J.carrier) : h.inverse θ e (h.chart θ e v z) = z := by
  refine Prod.ext (h.chart_time θ e hz) (PiLp.ext fun i => ?_)
  exact h.chart_coordinate θ e hz i.succ

theorem chart_inverse {p : M} (hp : u (p,θ) = v) : h.chart θ e v (h.inverse θ e p) = p := by
  refine h.point_eq θ e rfl fun i => ?_
  exact Fin.cases hp (fun i => rfl) i

include hs

theorem chart_extension [IsManifold S ∞ N] (hz : z ∈ Strip r s) {a : M}
    (ha : h.chart θ e v z ∈ (extChartAt I a).source) :
    ∃ (G : ℝ × X → E) (D : Set (ℝ × X)), IsOpen D ∧ z ∈ D ∧ ContDiffOn ℝ ∞ G D ∧
      ∀ w ∈ Strip r s ∩ D, h.chart θ e v w ∈ (extChartAt I a).source ∧
        G w = extChartAt I a (h.chart θ e v w) := by
  obtain ⟨G,D,ho,hm,hG,he⟩ := h.joint_extension θ e (z := label v z) (hs hz.1) ha
  exact ⟨G ∘ label v,label v ⁻¹' D,ho.preimage (label_smooth v).continuous,hm,
    hG.comp (label_smooth v).contDiffOn fun _ hw => hw,fun w hw => he _ hw.2 (hs hw.1.1)⟩

theorem chart_continuous [IsManifold S ∞ N] : ContinuousOn (h.chart θ e v) (Strip r s) := by
  intro z hz
  let a := h.chart θ e v z
  have ha : a ∈ (extChartAt I a).source := mem_extChartAt_source _
  obtain ⟨G,D,ho,hm,hG,he⟩ := h.chart_extension θ e hs hz ha
  have hc : ContinuousAt (fun w => (extChartAt I a).symm (G w)) z := by
    refine ContinuousAt.comp (f := G) (g := (extChartAt I a).symm) ?_
      (hG.continuousOn.continuousAt (ho.mem_nhds hm))
    rw [(he z ⟨hz,hm⟩).2]
    exact continuousAt_extChartAt_symm a
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)] with w hw hD
    rw [(he w ⟨hw,hD⟩).2,(extChartAt I a).left_inv (he w ⟨hw,hD⟩).1]
  · rw [(he z ⟨hz,hm⟩).2,(extChartAt I a).left_inv ha]

theorem chart_smooth [IsManifold S ∞ N] : ContMDiffOn 𝓒 I ∞ (h.chart θ e v) (Strip r s) := by
  intro z hz
  obtain ⟨G,D,ho,hm,hG,he⟩ := h.chart_extension θ e hs hz (mem_extChartAt_source (I := I) _)
  refine contMDiffWithinAt_iff_target.mpr ⟨h.chart_continuous θ e hs z hz,?_⟩
  refine ((hG.contDiffAt (ho.mem_nhds hm)).contDiffWithinAt.congr_of_eventuallyEq ?_
    (he z ⟨hz,hm⟩).2.symm).contMDiffWithinAt
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)] with w hw hD
  exact (he w ⟨hw,hD⟩).2.symm

/-- The derivative of a scalar along the chart. -/
theorem chart_deriv [IsManifold S ∞ N] (hrs : r < s) (hz : z ∈ Strip r s) {f : M → ℝ}
    (hf : SmoothScalar I f) {φ : ℝ × X → ℝ} {ℓ : ℝ × X →L[ℝ] ℝ}
    (hφ : EqOn (f ∘ h.chart θ e v) φ (Strip r s)) (hℓ : HasFDerivAt φ ℓ z) (w : ℝ × X) :
    mvfderiv I f (h.chart θ e v z) (mfderivWithin 𝓒 I (h.chart θ e v) (Strip r s) z w) = ℓ w := by
  have hd : UniqueDiffWithinAt ℝ (Strip r s) z := ClosedData.unique hrs z hz
  have hh := mfderiv_comp_mfderivWithin z (hf.mdifferentiable _)
    ((h.chart_smooth θ e (v := v) hs z hz).mdifferentiableWithinAt (by simp))
    hd.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr hφ (hφ hz),
    hℓ.hasFDerivWithinAt.fderivWithin hd] at hh
  exact (DFunLike.congr_fun hh w).symm

/-- The time component and the derivatives of the optical coordinates of a coordinate vector. -/
theorem chart_push [IsManifold S ∞ N] (hrs : r < s) (hz : z ∈ Strip r s) (w : ℝ × X) :
    let x := mfderivWithin 𝓒 I (h.chart θ e v) (Strip r s) z w
    mvfderiv I t (h.chart θ e v z) x = w.1 ∧
      ∀ i, mvfderiv I (opticalCoordinate u θ e i) (h.chart θ e v z) x =
        (Fin.cons 0 w.2 : Fin 3 → ℝ) i := by
  refine ⟨h.chart_deriv θ e hs hrs hz h.slab.smooth_clock
    (fun y hy => h.chart_time θ e (hs hy.1)) hasFDerivAt_fst w,Fin.cases ?_ fun i => ?_⟩
  · exact h.chart_deriv θ e hs hrs hz (h.smooth_coordinate θ e 0) (φ := fun _ => v)
      (fun y hy => h.chart_coordinate θ e (hs hy.1) 0) (hasFDerivAt_const v z) w
  · let q : ℝ × X →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i : X →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ X)
    exact h.chart_deriv θ e hs hrs hz (h.smooth_coordinate θ e i.succ) (φ := q) (ℓ := q)
      (fun y hy => h.chart_coordinate θ e (hs hy.1) i.succ) q.hasFDerivAt w

/-- Step 3 of `st:short-null:fixed:charts`. The time derivative of the chart is `nℓ`. -/
theorem chart_velocity [IsManifold S ∞ N] (hrs : r < s) (hz : z ∈ Strip r s) :
    mfderivWithin 𝓒 I (h.chart θ e v) (Strip r s) z ((1,0) : ℝ × X) =
      lapse I g t (h.chart θ e v z) • h.phase.ell (h.chart θ e v z) θ := by
  obtain ⟨h₁,h₂⟩ := h.chart_push θ e (v := v) hs hrs hz (1,0)
  refine sub_eq_zero.mp (h.separated θ e _ _ ?_ fun i => ?_)
  · rw [map_sub,h₁,map_smul,smul_eq_mul,← h.family_L]
    exact sub_eq_zero.mpr (h.family.L_time _ θ).symm
  · rw [map_sub,h₂,map_smul,h.generator,smul_zero,sub_zero]
    exact Fin.cases rfl (fun i => rfl) i

/-- The section metric in the chart is comparable with the Euclidean metric. -/
theorem chart_bounds [IsManifold S ∞ N] (hrs : r < s) (hz : z ∈ Strip r s) (y : X) :
    let x := mfderivWithin 𝓒 I (h.chart θ e v) (Strip r s) z ((0,y) : ℝ × X)
    (9*K^6)⁻¹ * ‖y‖^2 ≤ g (h.chart θ e v z) x x ∧ g (h.chart θ e v z) x x ≤ 9*K^6 * ‖y‖^2 := by
  intro x
  obtain ⟨h₁,h₂⟩ := h.chart_push θ e (v := v) hs hrs hz (0,y)
  have hc := h.comparison θ e h₁
  have hy : ∑ i, mvfderiv I (opticalCoordinate u θ e i) (h.chart θ e v z) x^2 = ‖y‖^2 := by
    rw [Finset.sum_congr rfl fun i _ => by rw [h₂ i],Fin.sum_univ_succ,
      EuclideanSpace.real_norm_sq_eq]
    simp
  rw [hy] at hc
  exact ⟨(inv_mul_le_iff₀ (zero_lt_one.trans_le h.one_le_const)).mpr hc.1,hc.2⟩

/-- Theorem `st:short-null:fixed:charts`, the levels of the phase. The hypersurface
`{u(·,ω) = v, r ≤ t ≤ s}` with the generator `ℓ` and the chart `Ψ(t,y) = Q_{t,ω}⁻¹(v,y)` is a short
null slab with constant `9K⁶`. -/
def nullSlab [IsManifold S ∞ N] (v : ℝ) (hrs : r < s) :
    ShortNull.Slab I g t r s (9*K^6) where
  ambient := ⟨h.slab.dimension,h.slab.atlas,h.slab.metric,h.slab.smooth_clock,h.slab.timelike⟩
  lt := hrs
  short := by
    have h₁ : r ∈ Icc t₀ t₁ := h.interval ▸ hs (left_mem_Icc.mpr hrs.le)
    have h₂ : s ∈ Icc t₀ t₁ := h.interval ▸ hs (right_mem_Icc.mpr hrs.le)
    linarith [h.short,h₁.1,h₂.2]
  lapse_le p _ := (h.lapse_mem p).2
  one_le := h.one_le_const
  carrier := {p | t p ∈ Icc r s ∧ u (p,θ) = v}
  L p := h.phase.ell p θ
  Ψ := h.chart θ e v
  embedding := by
    refine Topology.IsEmbedding.of_comp (g := h.inverse θ e)
      (continuousOn_iff_continuous_restrict.mp (h.chart_continuous θ e hs))
      (h.inverse_continuous θ e) ?_
    have he : h.inverse θ e ∘ (Strip r s).restrict (h.chart θ e v) = Subtype.val :=
      funext fun z => h.inverse_chart θ e (hs z.property.1)
    rw [he]
    exact Topology.IsEmbedding.subtypeVal
  image := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨?_,h.chart_coordinate θ e (hs hz.1) 0⟩
      rw [h.chart_time θ e (hs hz.1)]
      exact hz.1
    · rintro ⟨ht,hu⟩
      exact ⟨h.inverse θ e p,⟨ht,mem_univ _⟩,h.chart_inverse θ e hu⟩
  extension z hz a ha := by
    obtain ⟨G,D,ho,hm,hG,he⟩ := h.chart_extension θ e hs hz ha
    exact ⟨G,D,ho,hm,hG,fun w hw => (he w hw).2⟩
  over_time z hz := h.chart_time θ e (hs hz.1)
  velocity z hz := h.chart_velocity θ e hs hrs hz
  orthogonal z hz w := by
    refine (h.phase.kernel_iff h.slab.toTemporalSlab _ θ _).mp ?_
    exact (h.chart_push θ e hs hrs hz w).2 0
  bounds z hz y := h.chart_bounds θ e hs hrs hz y

end Curvature.Optical.FixedPhase
