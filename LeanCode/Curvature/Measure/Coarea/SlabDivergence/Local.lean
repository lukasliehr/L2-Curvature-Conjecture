import Curvature.Measure.Coarea.SlabDivergence.Face
import Curvature.Analysis.Partition

/-!
# The divergence formula on a slab with two caps

Steps 3 and 4 of `st:coarea:slab-divergence`. In a chart which meets at most
one cap the coordinate flux is the cap integral. A finite partition of unity
adds the local formulas.
-/

open Filter Set Manifold Module IsManifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
noncomputable section

namespace Curvature.Coarea

open Harmonic (X)
open TimeCut (pack)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

/-- The time component of a field times the lapse. -/
def timeFlux {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace N] [ChartedSpace H N] (G : BilinearField I N)
    (τ : N → ℝ) (V : ∀ p : N, TangentSpace I p) (p : N) : ℝ :=
  lapse I G τ p * mvfderiv I τ p (V p)

namespace TemporalSlab

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold R ∞ N] {G : BilinearField R N} {K : Time.Domain} {τ : N → ℝ} {Q : K → Type*}
    [∀ s, TopologicalSpace (Q s)] [∀ s, ChartedSpace X (Q s)] [∀ s, IsManifold S ∞ (Q s)]
    {l : ∀ s, Q s → N} (h : TemporalSlab (V := X) R G K τ Q l)
    [∀ s, MeasurableSpace (Q s)] [∀ s, BorelSpace (Q s)] [∀ s, SecondCountableTopology (Q s)]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₀ : OrthonormalBasis ι ℝ TimeCut.Model) (b : OrthonormalBasis κ ℝ X)
    {V : ∀ p : N, TangentSpace R p} (hV : IsC1Field R V)

include h hV in
omit [∀ s, IsManifold S ∞ (Q s)] [∀ s, MeasurableSpace (Q s)] [∀ s, BorelSpace (Q s)]
  [∀ s, SecondCountableTopology (Q s)] in
theorem timeFlux_continuous : Continuous (timeFlux R G τ V) :=
  h.lapse_continuous.mul (field_derivative_continuous hV h.clock)

include h in
omit [IsManifold R ∞ N] [∀ s, IsManifold S ∞ (Q s)] [∀ s, MeasurableSpace (Q s)]
  [∀ s, BorelSpace (Q s)] [∀ s, SecondCountableTopology (Q s)] in
theorem level_compact (s : K) {L : Set N} (hL : IsCompact L) : IsCompact (l s ⁻¹' L) := by
  have hc : IsClosed (range (l s)) := by
    rw [h.levels]
    exact isClosed_eq h.clock.continuous continuous_const
  exact (Topology.IsClosedEmbedding.mk (h.embedding s) hc).isCompact_preimage hL

variable [T2Space N]

/-- A compactly supported continuous function is integrable on every level. -/
theorem level_integrable (s : K) {L : Set N} (hL : IsCompact L) {f : N → ℝ} (hf : Continuous f)
    (h₀ : ∀ p ∉ L, f p = 0) : Integrable (fun q => f (l s q)) (h.sliceVolume b s) := by
  haveI := (h.sliceVolume_properties b s).1
  haveI : T2Space (Q s) := (h.embedding s).t2Space
  exact (hf.comp (h.smooth s).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (h.level_compact s hL)
      fun q hq => by_contra fun hn => hq (h₀ _ hn))

section Localized

variable {φ : N → ℝ} (hφ : ContMDiff R 𝓘(ℝ,ℝ) 1 φ) {a : N} {L : Set N} (hL : IsCompact L)
    (hs : L ⊆ (extChartAt R a).source) (h₀ : ∀ p ∉ L, φ p = 0)

include h hφ hL hs h₀ hV in
/-- The integral of the flux density over the face of a chart at a cap. -/
theorem face_integral {s : K} {χ : OpenPartialHomeomorph (Q s) X}
    (c : FaceChart τ (l s) s.val a χ) {σ : ℝ} (hσ : ∀ k : ℝ, k ≠ 0 →
      (IsLeast K.carrier s.val → 0 < k) → (IsGreatest K.carrier s.val → k < 0) → |k| = σ * k) :
    ∫ y : X, chartFlux b₀ G (fun p => φ p • V p) a (pack (0,y)) 0 =
      σ * ∫ q, φ (l s q) * timeFlux R G τ V (l s q) ∂h.sliceVolume b s := by
  let f : Q s → ℝ := fun q => φ (l s q) * timeFlux R G τ V (l s q)
  let ρ := fun y => metricDensity b (Atlas.coefficients χ (inducedField S R (l s) G) y)
  have h₁ (y : X) : chartFlux b₀ G (fun p => φ p • V p) a (pack (0,y)) 0 =
      χ.target.indicator (fun y => σ * (f (χ.symm y) * ρ y)) y := by
    by_cases hy : y ∈ χ.target
    · rw [indicator_of_mem hy]
      obtain ⟨k,hk₀,hl,hu,hk⟩ := h.face_flux c hy b₀ b fun p => φ p • V p
      apply mul_left_cancel₀ hk₀
      rw [hk,hσ k hk₀ hl hu,map_smul,smul_eq_mul]
      change σ * k * (_ * (_ * _) * ρ y) = k * (σ * ((_ * (_ * _)) * ρ y))
      ring
    · rw [indicator_of_notMem hy,chartFlux]
      by_cases hz : pack (0,y) ∈ (extChartAt R a).target
      · let z := (extChartAt R a).symm (pack (0,y))
        have hz₁ : z ∈ (extChartAt R a).source := (extChartAt R a).map_target hz
        have hz₂ : extChartAt R a z = pack (0,y) := (extChartAt R a).right_inv hz
        have hz₃ : z ∈ range (l s) := by
          rw [h.levels]
          exact c.face z hz₁ (by rw [hz₂]; rfl)
        obtain ⟨q,hq⟩ := hz₃
        have hq' : q ∈ χ.source := by
          rw [c.source,mem_preimage,hq]
          exact hz₁
        have he := c.flat q hq'
        rw [hq,hz₂] at he
        have hy' : y = χ q := congrArg Prod.snd (pack.injective he)
        exact (hy (hy' ▸ χ.map_source hq')).elim
      · rw [indicator_of_notMem hz]
        rfl
  have hf : Integrable f (h.sliceVolume b s) :=
    h.level_integrable b s hL (hφ.continuous.mul (h.timeFlux_continuous hV))
      fun p hp => by rw [Pi.mul_apply,h₀ p hp,zero_mul]
  have hsupp : Function.support f ⊆ χ.source := fun q hq => by
    rw [c.source]
    refine hs (by_contra fun hn => hq ?_)
    change φ _ * _ = 0
    rw [h₀ _ hn,zero_mul]
  obtain ⟨-,h₂⟩ := (h.slice_metric s).toSmoothMetric.integral_chart b c.atlas hf hsupp
  simp_rw [h₁]
  rw [integral_indicator χ.open_target.measurableSet,integral_const_mul,h₂]
  rfl

variable (hatlas : HasChartExtensions R R (id : N → N))
    (hface : ∀ s : K, s.val ∈ K.ends → ∀ x : Q s, ∃ χ, FaceChart τ (l s) s.val (l s x) χ)
    {bot top : K} (hbot : IsLeast K.carrier bot.val) (htop : IsGreatest K.carrier top.val)
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]

include h hφ hL hs h₀ hV hatlas hface hbot htop in
/-- The divergence formula for a field localized in a chart which meets at most one cap. -/
theorem local_divergence (hcap : ∀ p ∈ L, τ p ∈ K.ends → τ p = τ a) :
    ∫ p, (φ p * divergence h.metric.toSmoothMetric V p + mvfderiv R φ p (V p))
        ∂h.metric.toSmoothMetric.volumeMeasure b₀ =
      (∫ q, φ (l top q) * timeFlux R G τ V (l top q) ∂h.sliceVolume b top) -
        ∫ q, φ (l bot q) * timeFlux R G τ V (l bot q) ∂h.sliceVolume b bot := by
  have hg := h.metric.toSmoothMetric
  have hz₀ : ∀ p ∉ L, φ p • V p = 0 := fun p hp => by rw [h₀ p hp,zero_smul]
  have hreg := chartFlux_regular b₀ hg hV hφ hL hs h₀ (a := a)
  rw [integral_divergence_chart b₀ hg hV hatlas hφ hL hs h₀,
    (half_space_flux hreg (compact_image hL hs) fun z hz => chartFlux_zero b₀ hz₀ hz).2]
  have hbt : IsLeast K.carrier bot.val ∨ IsGreatest K.carrier bot.val := .inl hbot
  have hne : bot.val ≠ top.val := by
    obtain ⟨u,hu,v,hv,huv⟩ := K.proper
    exact ((hbot.2 hu).trans_lt (huv.trans_le (htop.2 hv))).ne
  have hvan (s : K) (hs' : s.val ∈ K.ends) (hsa : s.val ≠ τ a) :
      ∫ q, φ (l s q) * timeFlux R G τ V (l s q) ∂h.sliceVolume b s = 0 := by
    refine (integral_congr_ae (Eventually.of_forall fun q => ?_)).trans (integral_zero _ _)
    have hq : l s q ∉ L := fun hq => hsa (by
      have := hcap _ hq (by rwa [h.level])
      rwa [h.level] at this)
    change φ _ * _ = 0
    rw [h₀ _ hq,zero_mul]
  have hb' : bot.val ∈ K.ends := (K.ends_iff _).mpr (.inl hbot)
  have ht' : top.val ∈ K.ends := (K.ends_iff _).mpr (.inr htop)
  by_cases ha : τ a ∈ K.ends
  · let s : K := ⟨τ a,h.values a⟩
    obtain ⟨x,hx⟩ : a ∈ range (l s) := by rw [h.levels]; rfl
    obtain ⟨χ,c⟩ := hface s ha x
    rw [hx] at c
    rcases (K.ends_iff _).mp ha with hl|hu
    · obtain rfl : s = bot := Subtype.ext (hl.unique hbot)
      rw [hvan top ht' hne.symm,zero_sub,h.face_integral b₀ b hV hφ hL hs h₀ c (σ := 1)
        fun k _ hk _ => by rw [abs_of_pos (hk hl),one_mul],one_mul]
    · obtain rfl : s = top := Subtype.ext (hu.unique htop)
      rw [hvan bot hb' hne,sub_zero,h.face_integral b₀ b hV hφ hL hs h₀ c (σ := -1)
        fun k _ _ hk => by rw [abs_of_neg (hk hu),neg_one_mul],neg_one_mul,neg_neg]
  · rw [hvan top ht' fun he => ha (he ▸ ht'),hvan bot hb' fun he => ha (he ▸ hb'),sub_zero,
      neg_eq_zero]
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    change chartFlux b₀ G (fun p => φ p • V p) a (pack (0,y)) 0 = 0
    rw [chartFlux]
    by_cases hz : pack (0,y) ∈ (extChartAt R a).target
    · let z := (extChartAt R a).symm (pack (0,y))
      have hz₁ : z ∈ (extChartAt R a).source := (extChartAt R a).map_target hz
      have hz₂ : extChartAt R a z = pack (0,y) := (extChartAt R a).right_inv hz
      have hb : (R).IsBoundaryPoint z := by
        rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
          (R).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ a)
            (by rwa [extChartAt_source] at hz₁)]
        intro hi
        have hi' := interior_mono (extChartAt_target_subset_range (I := R) a) hi
        rw [interior_range_modelWithCornersEuclideanHalfSpace] at hi'
        change 0 < extChartAt R a z 0 at hi'
        rw [hz₂] at hi'
        exact lt_irrefl _ hi'
      have hzL : z ∉ L := fun hq => ha (by
        have he : τ z ∈ K.ends := by
          rw [h.boundary] at hb
          rw [K.ends_iff]
          let r : K := ⟨τ z,h.values z⟩
          have hi := K.interior_iff r
          rw [K.mem_lowerEnd_iff,K.mem_upperEnd_iff,← not_or] at hi
          exact not_not.mp (mt hi.mpr hb.2)
        rwa [← hcap z hq he])
      rw [indicator_of_mem hz]
      change (_ • chartD R a z (φ z • V z)) 0 = 0
      rw [hz₀ z hzL,map_zero,smul_zero]
      rfl
    · rw [indicator_of_notMem hz]
      rfl

end Localized

end TemporalSlab

end Curvature.Coarea
