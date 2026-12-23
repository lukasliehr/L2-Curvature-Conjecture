import Curvature.Aggregation.CapInputs.GeometryClaims
import Curvature.Aggregation.CapInputs.ScalarData
import Curvature.TransportCap.Estimates

/-!
# Lifting a face or slab norm into a cap

Lemma `st:fd144-1:lift`. The cap `A_σ^m[Y;v_i]` of a jointly Borel array is bounded by the own-face
norm of `Y` with the factor `√Λ` if `Y` vanishes off the label interval and `1 ≤ p ≤ 2`, and by the
slab norms of `Y` with the factor `Λ` for all `p ≥ 1`. Both bounds are proved for the integral of
the lengths, from the absolute bounds of `st:a17-transport-cap:coarea` and `(K c_*)^m ≤ D_m`. In the
label chart of any angle the slab volume is comparable with `dt dz`. All constants are explicit in
the bound `ℓ` of the label interval and the constant `K_g` of the charts.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (Plane SliceFrame rank)

variable {S Kg : ℝ}

/-! ### Comparable measures -/

/-- For `1 ≤ p` the norms with respect to two measures are compared with the same constant. -/
theorem norm_comparable {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W] {μ ν : Measure X}
    {c : ℝ} (hc : 1 ≤ c) (h : μ ≤ ENNReal.ofReal c • ν) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : X → W) :
    eLpNorm f p μ ≤ ENNReal.ofReal c * eLpNorm f p ν := by
  have h₁ : 1 ≤ ENNReal.ofReal c := ENNReal.one_le_ofReal.mpr hc
  have h₂ : (1 / p).toReal ≤ 1 := by
    rw [one_div]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp)).trans_eq
      ENNReal.toReal_one
  refine (eLpNorm_le_of_measure_le_smul h).trans ?_
  rw [smul_eq_mul]
  exact mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le h₁ h₂).trans_eq (ENNReal.rpow_one _))
    le_rfl

/-- The measure `dt dz` on `[0,S] × ℝ × ℝ²`, for the labels `z = (v,y)` of one angle. -/
def labelMeasure (S : ℝ) : Measure (ℝ × (ℝ × Plane)) := (volume.restrict (Icc 0 S)).prod volume

namespace ChartedSlab

variable (G : ChartedSlab S Kg) (θ : Sphere)

/-- In the label chart of any angle the slab volume is comparable with `dt dz`. -/
theorem volume_labels :
    G.dV ≤ ENNReal.ofReal (4 * Kg) • (labelMeasure S).map (G.charts.chart θ).slide ∧
    (labelMeasure S).map (G.charts.chart θ).slide ≤ ENNReal.ofReal (4 * Kg) • G.dV := by
  have hK : 1 ≤ Kg := G.one_le
  have hd (t : ℝ) (ht : t ∈ Icc 0 S) (z : ℝ × Plane) :=
    (G.charts.chart θ).density_bounds hK (q := (t,z)) ht (G.n_mem _ ht) (G.family.b_mem _ ht θ)
  have hm (s : Set Event) (hs : MeasurableSet s) : (labelMeasure S).map (G.charts.chart θ).slide s =
      ∫⁻ z : ℝ × Plane, ∫⁻ t in Icc 0 S, s.indicator 1 ((G.charts.chart θ).point (t,z)) := by
    have h₁ : Measurable fun q => s.indicator (1 : Event → ℝ≥0∞) ((G.charts.chart θ).slide q) :=
      (measurable_one.indicator hs).comp (G.charts.chart θ).slide_measurable
    rw [← lintegral_indicator_one hs,lintegral_map (measurable_one.indicator hs)
      (G.charts.chart θ).slide_measurable,labelMeasure,lintegral_prod_symm _ h₁.aemeasurable]
    refine lintegral_congr fun z => setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    exact congrArg _ ((G.charts.chart θ).slide_eq (q := (t,z)) ht)
  have hv (s : Set Event) (hs : MeasurableSet s) : G.dV s = ∫⁻ z : ℝ × Plane, ∫⁻ t in Icc 0 S,
      ENNReal.ofReal ((G.charts.chart θ).density (t,z)) *
        s.indicator 1 ((G.charts.chart θ).point (t,z)) := by
    rw [← lintegral_indicator_one hs]
    exact (G.charts.chart θ).lintegral_volume (G.family.regular θ) (measurable_one.indicator hs)
  constructor
  · refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply,hm s hs,hv s hs,smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => mul_le_mul' ?_ le_rfl
    exact ENNReal.ofReal_le_ofReal ((hd t ht z).2.trans (by linarith))
  · refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply,hm s hs,hv s hs,smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have h₁ : 1 ≤ 4 * Kg * (G.charts.chart θ).density (t,z) := by
      have h₂ := (div_le_iff₀ (by linarith : 0 < 4 * Kg)).mp (hd t ht z).1
      linarith
    rw [← mul_assoc,← ENNReal.ofReal_mul (by linarith)]
    exact (one_mul _).symm.trans_le (mul_le_mul' (ENNReal.one_le_ofReal.mpr h₁) le_rfl)

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] {Z : Event → W} (hZ : Measurable ((Icc 0 S ×ˢ univ).restrict Z))
include hZ

/-- In the label chart of any angle the norms in `L^p(dμ₄)` and `L^p(dt dz)` of a Borel spatial
array are comparable, for all `1 ≤ p ≤ ∞`. -/
theorem norm_labels {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm Z p G.dV ≤ ENNReal.ofReal (4 * Kg) *
      eLpNorm (fun q => Z ((G.charts.chart θ).point q)) p (labelMeasure S) ∧
    eLpNorm (fun q => Z ((G.charts.chart θ).point q)) p (labelMeasure S) ≤
      ENNReal.ofReal (4 * Kg) * eLpNorm Z p G.dV := by
  have hK : 1 ≤ 4 * Kg := by linarith [G.one_le]
  have hs := (G.charts.chart θ).slide_measurable
  have h₁ : ∀ᵐ q ∂(labelMeasure S).map (G.charts.chart θ).slide, q.1 ∈ Icc 0 S :=
    (ae_map_iff hs.aemeasurable (measurable_fst measurableSet_Icc)).mpr
      (.of_forall (G.charts.chart θ).slide_mem)
  have h₂ : ∀ᵐ q ∂labelMeasure S, q.1 ∈ Icc 0 S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have h₃ : eLpNorm Z p ((labelMeasure S).map (G.charts.chart θ).slide) =
      eLpNorm (fun q => Z ((G.charts.chart θ).point q)) p (labelMeasure S) := by
    rw [eLpNorm_map_measure (slab_strongly h₁ hZ) hs.aemeasurable]
    exact eLpNorm_congr_ae (h₂.mono fun q hq => congrArg Z ((G.charts.chart θ).slide_eq hq))
  rw [← h₃]
  exact ⟨norm_comparable hK (G.volume_labels θ).1 hp Z,
    norm_comparable hK (G.volume_labels θ).2 hp Z⟩

omit [SecondCountableTopology W] in
/-- A Borel spatial array which vanishes off a closed label interval of one angle is bounded in
`L^p(dμ₄)`, `p < ∞`, by the length of the interval and its norms on the faces of the interval. It
is zero almost everywhere if the interval is a point. -/
theorem norm_interval {lo hi : ℝ}
    (hs : ∀ q : Event, q.1 ∈ Icc 0 S → G.phase.phase θ q ∉ Icc lo hi → Z q = 0) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    eLpNorm Z p G.dV ≤ ENNReal.ofReal (5/4) * (ENNReal.ofReal (hi - lo) ^ (1 / p.toReal) *
      ⨆ z ∈ Icc lo hi, eLpNorm Z p (G.face z θ)) ∧
    (hi ≤ lo → eLpNorm Z p G.dV = 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp'
  have hr₁ : 1 ≤ p.toReal := (ENNReal.toReal_one.symm.trans_le (ENNReal.toReal_mono hp' hp))
  set M : ℝ≥0∞ := ⨆ z ∈ Icc lo hi, eLpNorm Z p (G.face z θ) with hM
  set Z₀ : Event → W := (Icc 0 S ×ˢ univ).indicator Z with hZ₀
  have hm : Measurable Z₀ := TransportCap.extend_measurable (measurableSet_Icc.prod .univ) hZ
  have he {q : Event} (hq : q.1 ∈ Icc 0 S) : Z₀ q = Z q :=
    indicator_of_mem (show q ∈ Icc 0 S ×ˢ (univ : Set Space) from ⟨hq,mem_univ _⟩) Z
  have h₁ : ∫⁻ q, ‖Z₀ q‖ₑ ^ p.toReal ∂G.dV ≤ ENNReal.ofReal (5/4) *
      ∫⁻ s, ∫⁻ q, ‖Z₀ q‖ₑ ^ p.toReal ∂G.family.face s θ :=
    G.family.coarea_le θ (hm.enorm.pow_const _)
  have h₂ (s : ℝ) : ∫⁻ q, ‖Z₀ q‖ₑ ^ p.toReal ∂G.family.face s θ ≤
      (Icc lo hi).indicator (fun _ => M ^ p.toReal) s := by
    rw [G.face_eq]
    by_cases h : s ∈ Icc lo hi
    · rw [indicator_of_mem h]
      have h₃ : ∫⁻ q, ‖Z₀ q‖ₑ ^ p.toReal ∂G.face s θ = eLpNorm Z p (G.face s θ) ^ p.toReal := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp',← ENNReal.rpow_mul,
          one_div_mul_cancel hr.ne',ENNReal.rpow_one]
        exact lintegral_congr_ae ((G.face_mem s θ).mono fun q hq => by
          simp only [he hq.1])
      rw [h₃]
      exact ENNReal.rpow_le_rpow (le_iSup₂ (f := fun z (_ : z ∈ Icc lo hi) =>
        eLpNorm Z p (G.face z θ)) s h) hr.le
    · rw [indicator_of_notMem h]
      refine (lintegral_congr_ae ((G.face_mem s θ).mono fun q hq => ?_)).trans_le
        (lintegral_zero (α := Event)).le
      rw [he hq.1,hs q hq.1 (hq.2 ▸ h),enorm_zero,ENNReal.zero_rpow_of_pos hr]
  have h₄ : eLpNorm Z p G.dV ^ p.toReal ≤
      ENNReal.ofReal (5/4) * (M ^ p.toReal * ENNReal.ofReal (hi - lo)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp',← ENNReal.rpow_mul,
      one_div_mul_cancel hr.ne',ENNReal.rpow_one]
    refine (lintegral_congr_ae (G.dV_mem.mono fun q hq => ?_)).trans_le (h₁.trans
      (mul_le_mul' le_rfl ((lintegral_mono h₂).trans_eq ?_)))
    · simp only [he hq]
    · rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]
  have h₅ : 1 ≤ ENNReal.ofReal (5/4) := ENNReal.one_le_ofReal.mpr (by norm_num)
  have h₆ : eLpNorm Z p G.dV ≤ ENNReal.ofReal (5/4) *
      (ENNReal.ofReal (hi - lo) ^ (1 / p.toReal) * M) := by
    refine (ENNReal.rpow_le_rpow_iff hr).mp (h₄.trans ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ← ENNReal.rpow_mul,one_div_mul_cancel hr.ne',ENNReal.rpow_one,
      mul_comm (M ^ p.toReal)]
    exact mul_le_mul' ((ENNReal.rpow_one _).symm.trans_le
      (ENNReal.rpow_le_rpow_of_exponent_le h₅ hr₁)) le_rfl
  refine ⟨h₆,fun h => ?_⟩
  have h₇ : eLpNorm Z p G.dV ^ p.toReal ≤ 0 := h₄.trans_eq (by
    rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h),mul_zero,mul_zero])
  exact (ENNReal.rpow_eq_zero_iff_of_pos hr).mp (le_zero_iff.mp h₇)

end ChartedSlab

/-! ### The integral of the lengths -/

/-- The factor `(K c)^k` of a cap of rank `k` is at most the weight `D_k`. -/
theorem power_le_rank {K A C c : ℝ} (hK : 0 ≤ K) (hA : K ≤ A) (hC : 1 ≤ C) (hc : 0 ≤ c) (k : ℕ) :
    (K * c) ^ k ≤ rank A C c k := by
  have h₁ : (K * c) ^ k ≤ (A * c) ^ k :=
    pow_le_pow_left₀ (mul_nonneg hK hc) (mul_le_mul_of_nonneg_right hA hc) k
  have h₂ : 1 ≤ (1 + (k:ℝ)) ^ 4 := one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])
  have h₃ : 0 ≤ (A * c) ^ k := pow_nonneg (mul_nonneg (hK.trans hA) hc) k
  calc (K * c) ^ k ≤ 1 * (A * c) ^ k := h₁.trans_eq (one_mul _).symm
    _ ≤ C * (A * c) ^ k := mul_le_mul_of_nonneg_right hC h₃
    _ ≤ C * (A * c) ^ k * (1 + (k:ℝ)) ^ 4 :=
      le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hC) h₃) h₂

namespace ChordCap

variable {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ} (c : ChordCap G h K)
    (e : SliceFrame G.slab) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The integral of the length of the density of the cap `A_ν^k[X]` over the angles. -/
def total (a : ℤ) (k : ℕ) (X : Event → Sphere → W) (q : Event) : ℝ≥0∞ :=
  ∫⁻ θ in c.cap, ‖c.density e a k X q θ‖ₑ ∂σ

theorem total_eq (a : ℤ) (k : ℕ) (X : Event → Sphere → W) :
    c.total e a k X = (c.capData.operator e).absolute a k X :=
  funext fun q => lintegral_congr fun θ =>
    TransportCap.Operator.integrand_norm (o := c.capData.operator e) q θ

theorem signed_total (a : ℤ) (k : ℕ) (X : Event → Sphere → W) (q : Event) :
    ‖c.signed e a k X q‖ₑ ≤ c.total e a k X q := by
  rw [c.total_eq]
  exact TransportCap.Operator.signed_le (o := c.capData.operator e) q

end ChordCap

/-! ### The two lifts -/

namespace ScalarPair

variable {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G) (m : Fin 2)

/-- A symbol is jointly Borel on the slab times the closed cap `B_σ`. -/
def Borel {W : Type*} [MeasurableSpace W] (Y : Event → Sphere → W) : Prop :=
  Measurable (((Icc 0 S ×ˢ univ) ×ˢ P.B m).restrict (Function.uncurry Y))

/-- A symbol vanishes off the closed label interval of its own angle, for the angles in `B_σ`. -/
def Supported {W : Type*} [Zero W] (Y : Event → Sphere → W) : Prop :=
  ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B m,
    G.phase.phase θ q ∉ Icc P.symbol.lo P.symbol.hi → Y q θ = 0

section Cap

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (e : SliceFrame G.slab) (i : ℤ)
    (k : ℕ)

/-- The density `η_σ (Y_ω ⊗ w_ω^{⊗k}) F_i(u_ω,ω)` of the cap `A_σ^k[Y;v_i]`. -/
def integrand (Y : Event → Sphere → W) (q : Event) (θ : Sphere) :
    PiLp 2 fun _ : Fin k → Fin 3 => W := (P.cap m).density e (-i) k Y q θ

/-- The integral over the angles of the length of the density of the cap `A_σ^k[Y;v_i]`. -/
def total (Y : Event → Sphere → W) : Event → ℝ≥0∞ := (P.cap m).total e (-i) k Y

theorem total_apply (Y : Event → Sphere → W) (q : Event) :
    P.total m e i k Y q = ∫⁻ θ in P.B m, ‖P.integrand m e i k Y q θ‖ₑ ∂σ := rfl

theorem A_apply (Y : Event → Sphere → W) (q : Event) :
    P.A m e i k Y q = ∫ θ in P.B m, P.integrand m e i k Y q θ ∂σ := rfl

/-- The length of a cap is at most the integral of the lengths. -/
theorem A_total (Y : Event → Sphere → W) (q : Event) :
    ‖P.A m e i k Y q‖ₑ ≤ P.total m e i k Y q := (P.cap m).signed_total e (-i) k Y q

theorem index_mem {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) : -i ∈ Icc (-2:ℤ) 1 :=
  ⟨by have := hi.2; omega,by have := hi.1; omega⟩

theorem D_eq : P.D k = rank κ.A κ.C P.spectral.c k := rfl

theorem γ_nonneg : 0 ≤ P.γ m := Real.sqrt_nonneg _

theorem power_le : (κ.single.K * P.spectral.c) ^ k ≤ P.D k :=
  power_le_rank (zero_le_one.trans κ.single.one_le_K) (κ.single_le.trans κ.K_le_A) κ.one_le_C
    P.spectral.c_pos.le k

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace W] [BorelSpace W] {Y : Event → Sphere → W} {i : ℤ}

/-- Where the integral of the lengths has a finite norm the angular integral converges absolutely
almost everywhere. -/
theorem converges (hY : P.Borel m Y) {p : ℝ≥0∞} (hp : p ≠ 0)
    (h : eLpNorm (P.total m e i k Y) p G.dV ≠ ⊤) :
    ∀ᵐ q ∂G.dV, IntegrableOn (P.integrand m e i k Y q) (P.B m) σ := by
  have h₁ := ((P.cap m).capData.faces e).converges (a := -i) (k := k) (H := Y) (q := p) hY hp
    ((P.cap m).total_eq e (-i) k Y ▸ h)
  filter_upwards [h₁,G.dV_mem] with q hq hq'
  exact (TransportCap.Operator.integrable_iff (o := (P.cap m).capData.operator e) hY
    ⟨hq',mem_univ _⟩).mpr hq

/-- The supported lift. For `1 ≤ p ≤ 2` and an array which vanishes off the label interval, the
integral of the lengths in the cap is bounded in `L^p(dμ₄)` by `D_m γ_σ √Λ` times the own-face
norm of the array. -/
theorem lift_face (hi : i ∈ Icc (0:ℤ) 2) (hY : P.Borel m Y) (hs : P.Supported m Y) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≤ 2) :
    eLpNorm (P.total m e i k Y) p G.dV ≤ ENNReal.ofReal
      (64 * √(1 + |κ.ℓ|) * (P.D k * P.γ m * √P.spectral.Λ)) * G.own (P.B m) p Y ∧
    eLpNorm (P.A m e i k Y) p G.dV ≤ eLpNorm (P.total m e i k Y) p G.dV ∧
    (G.own (P.B m) p Y ≠ ⊤ →
      ∀ᵐ q ∂G.dV, IntegrableOn (P.integrand m e i k Y q) (P.B m) σ) := by
  have hb : eLpNorm (P.total m e i k Y) p G.dV ≤ ENNReal.ofReal
      (64 * √(1 + |κ.ℓ|) * (P.D k * P.γ m * √P.spectral.Λ)) * G.own (P.B m) p Y := by
    have h₁ := ((P.cap m).capData.faces e).interval_bound (k := k) (index_mem hi) hY hp hp'
      P.symbol.lo_le fun x hx θ hθ => hs x hx.1 θ hθ
    have ht : p ≠ ⊤ := (hp'.trans_lt (by norm_num)).ne
    have hr₁ : 1 ≤ p.toReal := ENNReal.toReal_one.symm.trans_le (ENNReal.toReal_mono ht hp)
    have hr₂ : p.toReal ≤ 2 := by
      simpa using ENNReal.toReal_mono (by norm_num) hp'
    have h₂ : (1 + (P.symbol.hi - P.symbol.lo)) ^ (1 / p.toReal - 1 / 2) ≤ √(1 + |κ.ℓ|) := by
      have h₃ : 1 ≤ 1 + (P.symbol.hi - P.symbol.lo) := by linarith [P.symbol.lo_le]
      have h₄ : 1 + (P.symbol.hi - P.symbol.lo) ≤ 1 + |κ.ℓ| := by
        linarith [P.width,le_abs_self κ.ℓ]
      have h₅ : 1 / p.toReal ≤ 1 := by
        rw [div_le_one (zero_lt_one.trans_le hr₁)]
        exact hr₁
      refine (Real.rpow_le_rpow_of_exponent_le h₃
        (show 1 / p.toReal - 1 / 2 ≤ 1 / 2 by linarith)).trans ?_
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt h₄
    have h₃ : 0 ≤ (1 + (P.symbol.hi - P.symbol.lo)) ^ (1 / p.toReal - 1 / 2) :=
      Real.rpow_nonneg (by linarith [P.symbol.lo_le]) _
    refine ((congrArg (fun f => eLpNorm f p G.dV) ((P.cap m).total_eq e (-i) k Y)).trans_le
      h₁).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (G.own_le (P.cap m).cap_measurable p Y))
    have h₄ : 0 ≤ (κ.single.K * P.spectral.c) ^ k := pow_nonneg (mul_nonneg
      (zero_le_one.trans κ.single.one_le_K) P.spectral.c_pos.le) k
    have h₅ : (κ.single.K * P.spectral.c) ^ k ≤ P.D k := P.power_le k
    have h₆ : 64 * P.spectral.c * (κ.single.K * P.spectral.c) ^ k ≤ 64 * P.D k := by
      refine (mul_le_mul_of_nonneg_right (by linarith [P.spectral.c_le] :
        64 * P.spectral.c ≤ 64) h₄).trans (by linarith)
    have h₇ : 0 ≤ √P.spectral.Λ * P.γ m := mul_nonneg (Real.sqrt_nonneg _) (P.γ_nonneg m)
    calc 64 * P.spectral.c * (κ.single.K * P.spectral.c) ^ k * √P.spectral.Λ * P.γ m *
          (1 + (P.symbol.hi - P.symbol.lo)) ^ (1 / p.toReal - 1 / 2) =
        64 * P.spectral.c * (κ.single.K * P.spectral.c) ^ k * (√P.spectral.Λ * P.γ m) *
          (1 + (P.symbol.hi - P.symbol.lo)) ^ (1 / p.toReal - 1 / 2) := by ring
      _ ≤ 64 * P.D k * (√P.spectral.Λ * P.γ m) * √(1 + |κ.ℓ|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h₆ h₇) h₂ h₃
          (mul_nonneg (by linarith [P.D_pos k]) h₇)
      _ = _ := by ring
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  exact ⟨hb,eLpNorm_mono_enorm fun q => P.A_total m e i k Y q,fun h => P.converges m e k hY hp₀
    (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.lt_top)).ne⟩

/-- The bulk lift. For `1 ≤ p ≤ ∞` the integral of the lengths in the cap is bounded in `L^p(dμ₄)`
by `D_m γ_σ Λ` times the supremum over the angles of the norms of the array in `L^p(dμ₄)`. -/
theorem lift_bulk (hi : i ∈ Icc (0:ℤ) 2) (hY : P.Borel m Y) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (P.total m e i k Y) p G.dV ≤ ENNReal.ofReal
      (64 * (P.D k * P.γ m * P.spectral.Λ)) * ⨆ θ ∈ P.B m, eLpNorm (fun q => Y q θ) p G.dV ∧
    eLpNorm (P.A m e i k Y) p G.dV ≤ eLpNorm (P.total m e i k Y) p G.dV ∧
    ((⨆ θ ∈ P.B m, eLpNorm (fun q => Y q θ) p G.dV) ≠ ⊤ →
      ∀ᵐ q ∂G.dV, IntegrableOn (P.integrand m e i k Y q) (P.B m) σ) := by
  have hb : eLpNorm (P.total m e i k Y) p G.dV ≤ ENNReal.ofReal
      (64 * (P.D k * P.γ m * P.spectral.Λ)) * ⨆ θ ∈ P.B m, eLpNorm (fun q => Y q θ) p G.dV := by
    have h₁ := ((P.cap m).capData.faces e).bulk_bound (k := k) (index_mem hi) hY hp
    refine ((congrArg (fun f => eLpNorm f p G.dV) ((P.cap m).total_eq e (-i) k Y)).trans_le
      h₁).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (essSup_le_of_ae_le _
        ((ae_restrict_mem (P.cap m).cap_measurable).mono fun θ hθ => ?_)))
    · have h₄ : 0 ≤ (κ.single.K * P.spectral.c) ^ k := pow_nonneg (mul_nonneg
        (zero_le_one.trans κ.single.one_le_K) P.spectral.c_pos.le) k
      have h₅ : (κ.single.K * P.spectral.c) ^ k ≤ P.D k := P.power_le k
      have h₆ : 64 * P.spectral.c * (κ.single.K * P.spectral.c) ^ k ≤ 64 * P.D k := by
        refine (mul_le_mul_of_nonneg_right (by linarith [P.spectral.c_le] :
          64 * P.spectral.c ≤ 64) h₄).trans (by linarith)
      have h₇ : 0 ≤ P.spectral.Λ * P.γ m := mul_nonneg (Λ_pos _).le (P.γ_nonneg m)
      calc 64 * P.spectral.c * (κ.single.K * P.spectral.c) ^ k * P.spectral.Λ * P.γ m =
          64 * P.spectral.c * (κ.single.K * P.spectral.c) ^ k * (P.spectral.Λ * P.γ m) := by ring
        _ ≤ 64 * P.D k * (P.spectral.Λ * P.γ m) := mul_le_mul_of_nonneg_right h₆ h₇
        _ = _ := by ring
    · exact le_iSup₂ (f := fun θ (_ : θ ∈ P.B m) => eLpNorm (fun q => Y q θ) p G.dV) θ hθ
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  exact ⟨hb,eLpNorm_mono_enorm fun q => P.A_total m e i k Y q,fun h => P.converges m e k hY hp₀
    (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.lt_top)).ne⟩

end Cap

end ScalarPair

end Curvature.Aggregation.CapInputs
