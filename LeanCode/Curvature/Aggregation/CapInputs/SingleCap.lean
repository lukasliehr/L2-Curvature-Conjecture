import Curvature.Aggregation.CapInputs.Slab
import Curvature.Aggregation.CapInputs.SpectralCaps
import Curvature.Optical.Buffer.Angular.PhaseBox

/-!
# Properties of the physical caps

The assertions of `st:fm137-1:physical-cap-input`. By compactness one label interval serves all
powers, scales and centres, and the symbol is bounded in the angle at every point of the slab. The
absolute spectral integral is then finite, so by Fubini the cap at a point, the time faces
included, is the integral against the weighted spectral datum.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (slabVolume sectionArea joint_u joint_continuousOn)
open Optical.NormalData (Event)
open Slab (side)
open TransportCap (Plane SliceFrame rank turn values)

/-! ### Blocks of slots -/

section Blocks

variable {ι κ W : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable (ι κ W) in
/-- The exchange of two blocks of slots is a unitary reindexing. -/
def blockSwap : (PiLp 2 fun _ : ι => PiLp 2 fun _ : κ => W) ≃ₗᵢ[ℂ]
    PiLp 2 fun _ : κ => PiLp 2 fun _ : ι => W where
  toFun x := WithLp.toLp 2 fun j => WithLp.toLp 2 fun i => x i j
  invFun x := WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => x j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(WithLp.toLp 2 fun j => WithLp.toLp 2 fun i => x i j :
      PiLp 2 fun _ : κ => PiLp 2 fun _ : ι => W)‖ ^ 2 = ‖x‖ ^ 2
    simp only [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_comm

end Blocks

variable {S Kg : ℝ}

/-! ### The slab and the symbol -/

namespace ChartedSlab

variable (G : ChartedSlab S Kg)

theorem face_eq (v : ℝ) (θ : Sphere) : G.family.face v θ = G.face v θ :=
  TransportCap.face_phase G.phase (mem_univ θ) v

/-- The essential supremum over the faces is at most the supremum over all faces. -/
theorem own_le {W : Type*} [NormedAddCommGroup W] {B : Set Sphere} (hB : MeasurableSet B)
    (d : ℝ≥0∞) (X : Event → Sphere → W) :
    TransportCap.own G.family.face B d X ≤ G.own B d X :=
  TransportCap.own_le hB fun θ hθ v => by
    rw [G.face_eq]
    exact (le_iSup (fun v => eLpNorm (fun q => X q θ) d (G.face v θ)) v).trans
      (le_iSup₂_of_le θ hθ le_rfl)

theorem face_le_own {W : Type*} [NormedAddCommGroup W] {B : Set Sphere} {θ : Sphere} (hθ : θ ∈ B)
    (v : ℝ) (d : ℝ≥0∞) (X : Event → Sphere → W) :
    eLpNorm (fun q => X q θ) d (G.face v θ) ≤ G.own B d X :=
  (le_iSup (fun v => eLpNorm (fun q => X q θ) d (G.face v θ)) v).trans
    (le_iSup₂_of_le θ hθ le_rfl)

/-- The labels of all angles on a bounded region lie in one closed interval, which does not depend
on the power, the scale or the centre. -/
theorem exists_interval (r : ℝ) : ∃ lo hi : ℝ, lo ≤ hi ∧ ∀ q : Event, q.1 ∈ Icc 0 S →
    ‖q.2‖ ≤ r → ∀ θ, G.phase.phase θ q ∈ Icc lo hi := by
  have hc : ContinuousOn (fun z : Event × Sphere => G.phase.phase z.2 z.1)
      ((Icc 0 S ×ˢ closedBall (0 : Space) r) ×ˢ univ) :=
    (joint_continuousOn (joint_u (P := G.phase))).mono
      (prod_mono (prod_mono subset_rfl (subset_univ _)) subset_rfl)
  have hk : IsCompact ((Icc 0 S ×ˢ closedBall (0 : Space) r) ×ˢ (univ : Set Sphere)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod isCompact_univ
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨-|M|,|M|,(neg_nonpos.mpr (abs_nonneg M)).trans (abs_nonneg M),fun q hq hr θ => ?_⟩
  exact abs_le.mp ((hM (q,θ) ⟨⟨hq,mem_closedBall_zero_iff.mpr hr⟩,mem_univ θ⟩).trans
    (le_abs_self M))

/-- One closed label interval serves the symbols of all powers with a given cutoff. -/
theorem symbol_interval (F : LabelCutoff) : ∃ lo hi : ℝ, lo ≤ hi ∧ ∀ (p : ℕ) (q : Event),
    q.1 ∈ Icc 0 S → ∀ θ, G.phase.phase θ q ∉ Icc lo hi →
      traceAmplitude G.phase (fun q => F.χ₀ q.2) p q θ = 0 := by
  obtain ⟨lo,hi,h,hI⟩ := G.exists_interval (2 * F.R)
  refine ⟨lo,hi,h,fun p q hq θ hθ => ?_⟩
  have hr : 2 * F.R ≤ ‖q.2‖ := by
    by_contra! hr
    exact hθ (hI q hq hr.le θ)
  rw [traceAmplitude,F.zero _ hr,zero_mul,zero_mul]

end ChartedSlab

namespace SymbolData

variable {G : ChartedSlab S Kg} (F : SymbolData G)

theorem f_joint : G.phase.JointFunction F.f :=
  traceAmplitude_joint G.phase F.p (F.smooth.comp contDiff_snd).contDiffOn

theorem f_zero {q : Event} (hq : 2 * F.R ≤ ‖q.2‖) (θ : Sphere) : F.f q θ = 0 := by
  rw [f,traceAmplitude,F.zero _ hq,zero_mul,zero_mul]

theorem f_smooth (θ : Sphere) :
    ContDiffOn ℝ ∞ (fun q => F.f q θ) (side (Icc 0 S) Space) := by
  have h : TransportCap.JointSmooth (Time.Domain.closedInterval G.pos) Space F.f :=
    fun χ hχ ψ hψ => (F.f_joint χ hχ ψ hψ).mono fun q hq => ⟨⟨hq.1.1,hq.1.2⟩,hq.2,mem_univ _⟩
  exact Buffer.function_contDiff (h.at_angle θ)

/-- At every time the symbol is a smooth function on the slice. -/
theorem slice_smooth {t : ℝ} (ht : t ∈ Icc 0 S) (θ : Sphere) :
    ContDiff ℝ ∞ fun x : Space => F.f (t,x) θ :=
  contDiffOn_univ.mp ((F.f_smooth θ).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ _ => ⟨ht,mem_univ _⟩)

private theorem compact_section {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ}
    (h₀ : ∀ x, r ≤ ‖x‖ → g x = 0) {x : Plane → Space} (hx : ContDiff ℝ ∞ x) {y : Space → Plane}
    (hy : Continuous y) (h : ∀ z, y (x z) = z) :
    ContDiff ℝ ∞ (fun z => g (x z)) ∧ HasCompactSupport fun z => g (x z) := by
  refine ⟨hg.comp hx,HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Space) r).image hy) fun z hz => ?_⟩
  refine ⟨x z,mem_closedBall_zero_iff.mpr ?_,h z⟩
  by_contra! hr
  exact hz (h₀ _ hr.le)

/-- On every section the symbol is a smooth function with compact support. -/
theorem section_smooth {t : ℝ} (ht : t ∈ Icc 0 S) (θ : Sphere) (v : ℝ) :
    ContDiff ℝ ∞ (fun y : Plane => F.f (t,(G.charts.chart θ).x t (v,y)) θ) ∧
    HasCompactSupport fun y : Plane => F.f (t,(G.charts.chart θ).x t (v,y)) θ :=
  compact_section (F.slice_smooth ht θ) (fun x hx => F.f_zero (q := (t,x)) hx θ)
    (((G.charts.chart θ).smooth_x t ht).comp (contDiff_const.prodMk contDiff_id))
    ((G.charts.chart θ).smooth_y t ht).continuous fun y => (G.charts.chart θ).right t ht (v,y)

/-- At every point of the slab the symbol is bounded in the angle. -/
theorem bounded {q : Event} (hq : q.1 ∈ Icc 0 S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ, ‖F.symbol q θ‖ ≤ M := by
  have hc : ContinuousOn (fun θ : Sphere => F.f q θ) univ :=
    (joint_continuousOn F.f_joint).comp (f := fun θ : Sphere => (q,θ))
      (continuous_const.prodMk continuous_id).continuousOn fun θ _ => ⟨⟨hq,mem_univ _⟩,mem_univ θ⟩
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc
  refine ⟨|M|,abs_nonneg M,fun θ => ?_⟩
  rw [symbol,Complex.norm_real]
  exact (hM θ (mem_univ θ)).trans (le_abs_self M)

end SymbolData

namespace ChordCap

variable {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ} (c : ChordCap G h K)

/-! ### The caps -/

section Frame

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The length of a cap does not depend on the frame. -/
theorem signed_norm (e e' : SliceFrame G.slab) (a : ℤ) (k : ℕ) (X : Event → Sphere → W)
    {q : Event} (hq : q.1 ∈ Icc 0 S) : ‖c.signed e' a k X q‖ = ‖c.signed e a k X q‖ := by
  have h₁ := c.capData.signed_turn e e' (a := a) (k := k) hq (LinearIsometry.id (R := ℂ) (E := W))
    (f := X) (g := X) fun _ => rfl
  rw [signed,h₁,LinearIsometry.norm_map,LinearIsometry.norm_map]
  rfl

end Frame

section Exchange

variable {ι : Type*} [Fintype ι]

/-- The cap with the increment slots after the slots of the symbol. Its length is the same. -/
theorem signed_swap (e : SliceFrame G.slab) (a : ℤ) (k : ℕ)
    (X : Event → Sphere → PiLp 2 fun _ : ι => ℂ) (q : Event) :
    blockSwap (Fin k → Fin 3) ι ℂ (c.signed e a k X q) = ∫ θ in c.cap,
      ((c.η θ : ℂ) * c.datum.F a θ (G.phase.phase θ q)) •
        (WithLp.toLp 2 fun i => WithLp.toLp 2 fun I : Fin k → Fin 3 =>
          X q θ i * ((∏ m, e.vector q (c.w q θ) (I m) : ℝ) : ℂ)) ∂σ ∧
    ‖blockSwap (Fin k → Fin 3) ι ℂ (c.signed e a k X q)‖ = ‖c.signed e a k X q‖ := by
  refine ⟨?_,LinearIsometryEquiv.norm_map _ _⟩
  refine ((blockSwap (Fin k → Fin 3) ι ℂ).toContinuousLinearEquiv.integral_comp_comm
    _).symm.trans ?_
  refine integral_congr_ae (.of_forall fun θ => ?_)
  refine (map_smul (blockSwap (Fin k → Fin 3) ι ℂ) _ _).trans (congrArg _ ?_)
  ext i I
  exact mul_comm _ _

end Exchange

/-- The radial multiplier is at most four on the annulus. -/
theorem multiplier_le {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (ξ : Space) :
    ‖c.datum.h a ξ‖ ≤ 4 * ‖h.v ξ‖ :=
  TransportCap.Datum.h_le (c := c.datum) ha ξ

/-- The spectral datum `H = (λ/Λ)^a v` is integrable and `λH` is square integrable. Off a null set
of angles the Borel radial transform is the radial integral at every level. The radial tests in
`λ² dλ` and `λ⁴ dλ` are equivalent, so the exceptional angles are the ones of radial Plancherel. -/
theorem radial {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) :
    (Integrable (c.datum.h a) ∧ MemLp (fun ξ => ‖ξ‖ • c.datum.h a ξ) 2) ∧
    (∀ᵐ θ ∂σ, ∀ s, c.datum.F a θ s = ∫ r in Ioi (0:ℝ),
      Complex.exp (Complex.I * ↑(r * s)) * c.datum.h a (r • (θ : Space)) * (r:ℂ) ^ 2) ∧
    ∀ θ, (c.datum.mass a θ < ⊤ ↔ ∫⁻ r in Ioi (0:ℝ),
        ENNReal.ofReal (r ^ 4) * ‖c.datum.h a (r • (θ : Space))‖ₑ ^ 2 < ⊤) ∧
      (c.datum.mass a θ < ⊤ ↔ θ ∉ Spectral.exceptional (c.datum.h a)) ∧
      ∀ s, c.datum.F a θ s = Spectral.F (c.datum.h a) s θ :=
  ⟨spectral_integrable c.datum ha,radial_integral c.datum ha,fun θ =>
    ⟨radial_tests c.datum a θ,good_iff c.datum a θ,fun s => radial_eq c.datum a θ s⟩⟩

section Spectral

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace W] [BorelSpace W] (e : SliceFrame G.slab) {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1)
    (k : ℕ) {X : Event → Sphere → W} (hX : (c.capData.operator e).Borel X) {q : Event}
    (hq : q.1 ∈ Icc 0 S) {M : ℝ} (hM : ∀ θ ∈ c.cap, ‖X q θ‖ ≤ M) (h₀ : 0 ≤ M)
include ha hX hq hM h₀

/-- At a point where the symbol is bounded in the angle, the spectral integral of the cap converges
absolutely with the bound `sup |X| (K c_*)^k ‖H‖₁`. -/
theorem spectral_absolute :
    Integrable (Spectral.integrand (fun θ => G.phase.phase θ q)
      (Point.amplitude (c.capData.operator e) k X q) (c.datum.h a)) ∧
    ∫⁻ ξ, ‖Spectral.integrand (fun θ => G.phase.phase θ q)
      (Point.amplitude (c.capData.operator e) k X q) (c.datum.h a) ξ‖ₑ ≤
        ENNReal.ofReal (M * (K * h.c) ^ k) * ∫⁻ ξ, ‖c.datum.h a ξ‖ₑ ∧
    ∫⁻ ξ, ‖c.datum.h a ξ‖ₑ < ⊤ :=
  Point.absolute (c.capData.operator e) (k := k) ⟨hq,mem_univ _⟩ ha hX hM h₀

/-- The cap is the integral against the weighted spectral datum, also on the time faces. -/
theorem spectral_cap :
    c.signed e a k X q = Spectral.synthesis (fun θ => G.phase.phase θ q)
      (Point.amplitude (c.capData.operator e) k X q) (c.datum.h a) ∧
    c.signed e a k X q = ∫ θ : Sphere, ∫ r in Ioi (0:ℝ),
      (Complex.exp (Complex.I * ↑(r * G.phase.phase θ q)) * c.datum.h a (r • (θ : Space)) *
        (r:ℂ) ^ 2) • Point.amplitude (c.capData.operator e) k X q θ ∂volume ∂σ :=
  Point.cap_eq (c.capData.operator e) (k := k) ⟨hq,mem_univ _⟩ ha hX hM h₀

end Spectral

section Symbol

variable (F : SymbolData G) (e : SliceFrame G.slab)

theorem symbol_borel : (c.capData.operator e).Borel F.symbol := by
  have h₁ := TransportCap.joint_borel F.f_joint
  have h₂ : Measurable ((Optical.PhaseSlab.space (Time.Domain.closedInterval G.pos) Space ×ˢ
      c.cap).restrict (Function.uncurry F.f)) :=
    h₁.comp (measurable_inclusion (prod_mono subset_rfl (subset_univ _)))
  exact Complex.measurable_ofReal.comp h₂

/-- For the symbol `f` the identification with the spectral integral holds at every point. -/
theorem symbol_cap {a : ℤ} (ha : a ∈ Icc (-2:ℤ) 1) (k : ℕ) {q : Event} (hq : q.1 ∈ Icc 0 S) :
    Integrable (Spectral.integrand (fun θ => G.phase.phase θ q)
      (Point.amplitude (c.capData.operator e) k F.symbol q) (c.datum.h a)) ∧
    c.signed e a k F.symbol q = Spectral.synthesis (fun θ => G.phase.phase θ q)
      (Point.amplitude (c.capData.operator e) k F.symbol q) (c.datum.h a) ∧
    c.signed e a k F.symbol q = ∫ θ : Sphere, ∫ r in Ioi (0:ℝ),
      (Complex.exp (Complex.I * ↑(r * G.phase.phase θ q)) * c.datum.h a (r • (θ : Space)) *
        (r:ℂ) ^ 2) • Point.amplitude (c.capData.operator e) k F.symbol q θ ∂volume ∂σ := by
  obtain ⟨M,h₀,hM⟩ := F.bounded hq
  exact ⟨(c.spectral_absolute e ha k (c.symbol_borel F e) hq (fun θ _ => hM θ) h₀).1,
    c.spectral_cap e ha k (c.symbol_borel F e) hq (fun θ _ => hM θ) h₀⟩

end Symbol

/-! ### Larger constants -/

/-- The same cap with a larger chord constant. -/
def enlarge {K' : ℝ} (hK : K ≤ K') : ChordCap G h K' where
  toWeightedCap := c.toWeightedCap
  one_le := c.one_le.trans hK
  chord q hq θ hθ := (c.chord q hq θ hθ).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

theorem enlarge_signed {K' : ℝ} (hK : K ≤ K') {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (e : SliceFrame G.slab) (a : ℤ) (k : ℕ) (X : Event → Sphere → W) :
    (c.enlarge hK).signed e a k X = c.signed e a k X := rfl

end ChordCap

theorem rank_mono {A A' C C' c : ℝ} (hA : 0 ≤ A) (hA' : A ≤ A') (hC : 0 ≤ C) (hC' : C ≤ C')
    (hc : 0 ≤ c) (k : ℕ) : rank A C c k ≤ rank A' C' c k := by
  have h := hC.trans hC'
  unfold rank
  gcongr

theorem rank_nonneg {A C c : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : 0 ≤ c) (k : ℕ) :
    0 ≤ rank A C c k := by
  unfold rank
  positivity

/-- The estimates persist with larger constants, so two caps can be taken with the same ones. -/
theorem ChordCap.Estimates.mono {G : ChartedSlab S Kg} {h : AnnularDatum} {κ κ' : SingleConstants}
    {c : ChordCap G h κ.K} {F : SymbolData G} (H : c.Estimates F) (hK : κ.K ≤ κ'.K)
    (hA : κ.A ≤ κ'.A) (hC : κ.C ≤ κ'.C) : (c.enlarge hK).Estimates (κ := κ') F := by
  have h₀ : 0 ≤ κ.C := zero_le_one.trans κ.one_le_C
  have hA₀ : 0 ≤ κ.A := zero_le_one.trans (κ.one_le_K.trans κ.K_le_A)
  have he := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC F.e_pos.le)
  refine ⟨fun t ht v θ hθ => (H.section_le t ht v θ hθ).trans he,fun q hq θ hθ =>
    (H.sup_le q hq θ hθ).trans (mul_le_mul_of_nonneg_right hC F.e_pos.le),fun e a ha k =>
    (H.cap_le e a ha k).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (rank_mono hA₀ hA h₀ hC h.c_pos.le k) F.e_pos.le) (Real.sqrt_nonneg _)

end Curvature.Aggregation.CapInputs
