import Curvature.Aggregation.CapInputs.GeometryPair

/-!
# Consequences of the first-geometry data

The assertions in the text of Definition `st:fm144-1:geometry-cap-input` on the slab and on the
angles. The slab with its phases is a setting of `st:PIV-B2:setting`. By the margin
`6 · 2max(1,A,K) c_* / r_* ≤ (100K³)⁻¹` the inner product of two normals of one cap is positive, and
on the product of the caps `|N - N'| ≥ θ₀/(2K)` and `q = -|N - N'|²/2 < 0 < h = (1+s)|q|`. The
Gram--Schmidt frame of the Cartesian coordinates is a smooth orthonormal frame of the slices.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Chart (Form)
open IsManifold (maximalAtlas)
open Slab (side)
open TransportCap (SliceFrame tensorLength)

/-! ### The frame -/

section Frame

private theorem unit_smooth {U : Set Event} {B : Event → Form Space} {f : Event → Space}
    (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U) (h : ∀ p ∈ U, 0 < B p (f p) (f p)) :
    ContDiffOn ℝ ∞ (fun p => TransportCap.Ortho.unit (B p) (f p)) U :=
  ((((hB.clm_apply hf).clm_apply hf).sqrt fun p hp => (h p hp).ne').inv fun p hp =>
    (Real.sqrt_pos.mpr (h p hp)).ne').smul hf

private theorem triple_smooth {U : Set Event} {B : Event → Form Space}
    (b : Module.Basis (Fin 3) ℝ Space) (hB : ContDiffOn ℝ ∞ B U)
    (h : ∀ p ∈ U, ∀ v, v ≠ 0 → 0 < B p v v) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p => TransportCap.Ortho.triple b (B p) i) U := by
  have h₁ : ContDiffOn ℝ ∞ (fun p => TransportCap.Ortho.first b (B p)) U :=
    unit_smooth hB contDiffOn_const fun p hp => h p hp _ (b.ne_zero 0)
  have h₂ : ContDiffOn ℝ ∞ (fun p => TransportCap.Ortho.second₀ b (B p)) U :=
    contDiffOn_const.sub (((hB.clm_apply contDiffOn_const).clm_apply h₁).smul h₁)
  have h₃ : ContDiffOn ℝ ∞ (fun p => TransportCap.Ortho.second b (B p)) U :=
    unit_smooth hB h₂ fun p hp => h p hp _ (TransportCap.Ortho.second_ne b)
  have h₄ : ContDiffOn ℝ ∞ (fun p => TransportCap.Ortho.third₀ b (B p)) U :=
    (contDiffOn_const.sub (((hB.clm_apply contDiffOn_const).clm_apply h₁).smul h₁)).sub
      (((hB.clm_apply contDiffOn_const).clm_apply h₃).smul h₃)
  have h₅ : ContDiffOn ℝ ∞ (fun p => TransportCap.Ortho.third b (B p)) U :=
    unit_smooth hB h₄ fun p hp => h p hp _ (TransportCap.Ortho.third_ne b)
  fin_cases i
  · exact h₁
  · exact h₃
  · exact h₅

/-- The Gram--Schmidt frame of the Cartesian coordinate vectors is an orthonormal frame of the
slices, Borel in every chart and smooth up to the time faces. -/
theorem exists_smooth_frame {J : Time.Domain} (D : NormalSlab J Space Space) :
    ∃ e : SliceFrame D, ∀ i, (∀ p : Event, p.1 ∈ J.carrier → e.basis p i =
      TransportCap.Ortho.triple (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (D.slice p) i) ∧
        ContDiffOn ℝ ∞ (fun p => e.basis p i) (side J.carrier Space) := by
  classical
  let b : Module.Basis (Fin 3) ℝ Space := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he (p : Event) (hp : p.1 ∈ J.carrier) := TransportCap.Ortho.exists_basis b
    (PhaseSlab.slice_symm D (p := p) hp) fun v hv => PhaseSlab.slice_pos D (p := p) hp hv
  let c (p : Event) : Module.Basis (Fin 3) ℝ Space :=
    if hp : p.1 ∈ J.carrier then (he p hp).choose else b
  have hc (p : Event) (hp : p.1 ∈ J.carrier) (i : Fin 3) :
      c p i = TransportCap.Ortho.triple b (D.slice p) i := by
    rw [show c p = (he p hp).choose from dif_pos hp]
    exact (he p hp).choose_spec i
  have hs (i : Fin 3) : ContDiffOn ℝ ∞ (fun p => c p i) (side J.carrier Space) :=
    (triple_smooth b (fun p hp => D.slice_smoothWithin hp.1)
      (fun p hp v hv => PhaseSlab.slice_pos D hp.1 hv) i).congr fun p hp => hc p hp.1 i
  refine ⟨⟨c,fun p hp i j => ?_,fun i χ hχ => ?_⟩,fun i => ⟨fun p hp => hc p hp i,hs i⟩⟩
  · rw [hc p hp,hc p hp]
    exact TransportCap.Ortho.triple_ortho b (PhaseSlab.slice_symm D hp)
      (fun v hv => PhaseSlab.slice_pos D hp hv) i j
  · have h₁ : ContDiffOn ℝ ∞ χ χ.source :=
      contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas hχ)
    have h₂ : ContinuousOn (fderiv ℝ χ) χ.source :=
      h₁.continuousOn_fderiv_of_isOpen χ.open_source (by simp)
    refine Continuous.measurable (continuousOn_iff_continuous_restrict.mp ?_)
    refine ContinuousOn.congr (f := fun p : Event => fderiv ℝ χ p.2 (c p i)) ?_ fun p _ => ?_
    · exact (h₂.comp continuousOn_snd fun p hp => hp.2).clm_apply
        ((hs i).continuousOn.mono fun p hp => ⟨hp.1,mem_univ _⟩)
    · rw [mfderiv_eq_fderiv]
      rfl

end Frame

variable {S Kg : ℝ}

/-! ### The normals -/

namespace ChartedSlab

variable (G : ChartedSlab S Kg) {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

/-- Up to both time faces `Tu_ω = |∇u_ω| > 0` and `N_ω = -(Tu_ω)⁻¹ ∇u_ω`. -/
theorem rate_gradient (θ : Sphere) :
    G.slab.rate q (G.phase.phase θ) = G.slab.length q (G.phase.gradU q θ) ∧
      0 < G.slab.rate q (G.phase.phase θ) ∧
      G.N q θ = -((G.slab.rate q (G.phase.phase θ))⁻¹ • G.phase.gradU q θ) := by
  obtain ⟨h₁,h₂,h₃,-,-,h₄⟩ := Canonical.phase_fields G.phase hq (mem_univ θ)
  have h₅ : 0 < G.slab.rate q (G.phase.phase θ) := inv_pos.mp (h₂ ▸ h₁)
  have h₆ : G.slab.slice q (G.phase.gradU q θ) (G.phase.gradU q θ) =
      G.slab.rate q (G.phase.phase θ) ^ 2 := by linarith
  exact ⟨((congrArg Real.sqrt h₆).trans (Real.sqrt_sq h₅.le)).symm,h₅,h₃.trans (by rw [h₂])⟩

theorem gap_sq (θ θ' : Sphere) :
    Canonical.gap G.phase q θ θ' ^ 2 = 2 * (1 - Canonical.s G.phase q θ θ') := by
  have h₁ : G.slab.slice q (G.N q θ) (G.N q θ) = 1 :=
    PhaseSlab.normal_unit G.phase hq (mem_univ θ)
  have h₂ : G.slab.slice q (G.N q θ') (G.N q θ') = 1 :=
    PhaseSlab.normal_unit G.phase hq (mem_univ θ')
  have h₃ := PhaseSlab.slice_symm G.slab hq (G.N q θ') (G.N q θ)
  have h₀ : 0 ≤ G.slab.slice q (G.N q θ - G.N q θ') (G.N q θ - G.N q θ') := by
    by_cases h : G.N q θ - G.N q θ' = 0
    · rw [h,map_zero]
    · exact (PhaseSlab.slice_pos G.slab hq h).le
  refine (Real.sq_sqrt h₀).trans ?_
  change G.slab.slice q (G.N q θ - G.N q θ') (G.N q θ - G.N q θ') =
    2 * (1 - G.slab.slice q (G.N q θ) (G.N q θ'))
  simp only [map_sub,sub_apply]
  rw [h₃]
  linear_combination h₁ + h₂

/-- `s = 1 - |N - N'|²/2` and `q = -|N - N'|²/2`. -/
theorem s_eq (θ θ' : Sphere) :
    Canonical.s G.phase q θ θ' = 1 - Canonical.gap G.phase q θ θ' ^ 2 / 2 ∧
      Canonical.q G.phase q θ θ' = -(Canonical.gap G.phase q θ θ' ^ 2 / 2) := by
  have h := G.gap_sq hq θ θ'
  refine ⟨by linarith,?_⟩
  change Canonical.s G.phase q θ θ' - 1 = _
  linarith

theorem s_symm (θ θ' : Sphere) : Canonical.s G.phase q θ θ' = Canonical.s G.phase q θ' θ :=
  PhaseSlab.slice_symm G.slab hq _ _

omit hq in
theorem gap_symm (θ θ' : Sphere) :
    Canonical.gap G.phase q θ θ' = Canonical.gap G.phase q θ' θ := by
  have h : Canonical.diffN G.phase q θ θ' = (-1:ℝ) • Canonical.diffN G.phase q θ' θ := by
    rw [neg_one_smul]
    exact (neg_sub _ _).symm
  rw [Canonical.gap,h,TransportCap.slice_length_smul,abs_neg,abs_one,one_mul]
  rfl

end ChartedSlab

/-! ### Separation -/

namespace GeometryPair

variable {κ : GeometryConstants} {G : ChartedSlab S Kg} (P : GeometryPair κ G)

/-- The slab with its phases is a maximal vacuum setting of `st:PIV-B2:setting`. -/
def setting : Canonical.Setting S where
  toOpticalSlab := G.toOpticalSlab
  height_le := G.height_le
  lapse_le q hq := (G.n_mem q hq).2
  vacuum := P.vacuum
  maximal := P.maximal

/-- `E = e² γ_ν γ_ν'`. -/
def E : ℝ := P.symbol.e ^ 2 * (P.γ 0 * P.γ 1)

theorem one_le_K : 1 ≤ κ.K := κ.toPairConstants.one_le_K

theorem r₀_pos : 0 < κ.r₀ := zero_lt_one.trans_le κ.one_le_r₀

theorem r_pos : 0 < P.r := (r₀_pos (κ := κ)).trans_le P.far

/-- The numerical content of the margin. -/
theorem margin_small : κ.K * (P.spectral.c / κ.r₀) ≤ 1 / 1200 := by
  have hK := one_le_K (κ := κ)
  have hc : 0 ≤ P.spectral.c / κ.r₀ := (div_pos P.spectral.c_pos r₀_pos).le
  have h₁ : κ.K ≤ max 1 (max κ.A κ.K) := (le_max_right _ _).trans (le_max_right _ _)
  have h₂ : (100 * κ.K ^ 3)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    nlinarith [one_le_pow₀ hK (n := 3)]
  have h₃ := P.margin.trans h₂
  rw [mul_div_assoc] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₁ hc
  nlinarith

/-- `r_* ≤ r ≤ 2√Λ`. -/
theorem r_le : κ.r₀ ≤ P.r ∧ P.r ≤ 2 * √P.spectral.Λ := by
  refine ⟨P.far,?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left P.gap_le (Real.sqrt_nonneg _)

theorem δ_pos : 0 < P.δ :=
  div_pos P.spectral.c_pos (Real.sqrt_pos.mpr (ScalarPair.Λ_pos P.spectral))

/-- `2Kδ ≤ 4K c_* / r_* < 1`. -/
theorem cap_small : 2 * κ.K * P.δ ≤ 4 * κ.K * P.spectral.c / κ.r₀ ∧
    4 * κ.K * P.spectral.c / κ.r₀ < 1 := by
  have hs : 0 < √P.spectral.Λ := Real.sqrt_pos.mpr (ScalarPair.Λ_pos P.spectral)
  have h₁ : κ.r₀ / 2 ≤ √P.spectral.Λ := by linarith [P.r_le.1.trans P.r_le.2]
  have h₂ : P.δ ≤ P.spectral.c / (κ.r₀ / 2) :=
    div_le_div_of_nonneg_left P.spectral.c_pos.le (half_pos r₀_pos) h₁
  have h₃ := P.margin_small
  have h₄ : 4 * κ.K * P.spectral.c / κ.r₀ = 4 * (κ.K * (P.spectral.c / κ.r₀)) := by ring
  have h₅ : P.spectral.c / (κ.r₀ / 2) = 2 * (P.spectral.c / κ.r₀) := by field_simp
  have hK := zero_lt_one.trans_le (one_le_K (κ := κ))
  refine ⟨?_,by rw [h₄]; linarith⟩
  rw [h₄]
  rw [h₅] at h₂
  nlinarith [mul_le_mul_of_nonneg_left h₂ hK.le]

/-- `2δ/θ₀ = 2c_*/r ≤ 1/2`. -/
theorem cap_ratio : 2 * P.δ / P.gap = 2 * P.spectral.c / P.r ∧ 2 * P.spectral.c / P.r ≤ 1 / 2 := by
  have hs : 0 < √P.spectral.Λ := Real.sqrt_pos.mpr (ScalarPair.Λ_pos P.spectral)
  have hg := P.gap_pos
  refine ⟨?_,?_⟩
  · rw [ScalarPair.δ,ScalarPair.r]
    field_simp
  · have h₁ : P.spectral.c / P.r ≤ P.spectral.c / κ.r₀ :=
      div_le_div_of_nonneg_left P.spectral.c_pos.le r₀_pos P.far
    have h₂ := P.margin_small
    have h₃ : P.spectral.c / κ.r₀ ≤ κ.K * (P.spectral.c / κ.r₀) :=
      le_mul_of_one_le_left (div_pos P.spectral.c_pos r₀_pos).le one_le_K
    rw [mul_div_assoc]
    linarith

/-- The data with the roles of the centres exchanged. -/
def swap : GeometryPair κ G where
  toScalarPair := P.toScalarPair.swap
  vacuum := P.vacuum
  maximal := P.maximal
  frame := P.frame
  margin := P.margin
  far := P.far.trans_eq P.toScalarPair.swap_eq.2.1.symm
  sign q hq θ hθ θ' hθ' := (P.sign q hq θ' hθ' θ hθ).trans_eq (G.s_symm hq θ' θ)
  chord q hq θ hθ θ' hθ' := P.chord q hq θ (Or.symm hθ) θ' (Or.symm hθ')
  X := P.X
  Y := P.Y
  geometry m := P.geometry m.rev
  centres := by
    refine (congrArg (fun f => eLpNorm f 6 G.dV) (funext fun q => ?_)).trans_le
      (P.centres.trans_eq (congrArg (fun a => ENNReal.ofReal (κ.K₁ * P.symbol.η * a))
        P.toScalarPair.swap_eq.1.symm))
    have h : ((P.Y q (P.cap 1).ν - P.Y q (P.cap 0).ν,0) : Tensor.ComplexTensor Space 0 2) =
        (-1:ℝ) • ((P.Y q (P.cap 0).ν - P.Y q (P.cap 1).ν,0) : Tensor.ComplexTensor Space 0 2) :=
      Prod.ext ((neg_one_smul ℝ _).trans (neg_sub _ _)).symm (smul_zero _).symm
    refine (congrArg (tensorLength G.slab q) h).trans ?_
    rw [TransportCap.length_smul,abs_neg,abs_one,one_mul]

theorem swap_E : P.swap.E = P.E := congrArg (P.symbol.e ^ 2 * ·) (mul_comm _ _)

variable {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

/-- Within one closed cap the normals have distance less than one, and their inner product
`1 - |N_α - N_β|²/2` is positive. -/
theorem within_cap {m : Fin 2} {θ θ' : Sphere} (hθ : θ ∈ P.B m) (hθ' : θ' ∈ P.B m) :
    Canonical.gap G.phase q θ θ' < 1 ∧
      Canonical.s G.phase q θ θ' = 1 - Canonical.gap G.phase q θ θ' ^ 2 / 2 ∧
      0 < Canonical.s G.phase q θ θ' := by
  have hm : ∀ α ∈ P.B m, α ∈ (P.cap 0).cap ∪ (P.cap 1).cap := by
    fin_cases m
    · exact fun α h => Or.inl h
    · exact fun α h => Or.inr h
  have h₁ : ‖θ.val - θ'.val‖ ≤ 2 * P.δ := by
    have h := norm_sub_le_norm_sub_add_norm_sub θ.val (P.ν m).val θ'.val
    have h₂ := P.mem_B.mp hθ
    have h₃ := P.mem_B.mp hθ'
    rw [norm_sub_rev] at h₃
    linarith
  have h₂ := (P.chord q hq θ (hm θ hθ) θ' (hm θ' hθ')).2
  have h₃ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans (one_le_K (κ := κ)))
  have h₄ := P.cap_small
  have h₅ : Canonical.gap G.phase q θ θ' < 1 := by linarith
  have h₆ : 0 ≤ Canonical.gap G.phase q θ θ' := Real.sqrt_nonneg _
  refine ⟨h₅,(G.s_eq hq θ θ').1,?_⟩
  rw [(G.s_eq hq θ θ').1]
  nlinarith

/-- On the product of the caps `|N - N'| ≥ θ₀/(2K)` and `q = -|N - N'|²/2 < 0 < h = (1+s)|q|`. -/
theorem across_caps {θ θ' : Sphere} (hθ : θ ∈ P.B 0) (hθ' : θ' ∈ P.B 1) :
    P.gap / (2 * κ.K) ≤ Canonical.gap G.phase q θ θ' ∧
      Canonical.q G.phase q θ θ' = -(Canonical.gap G.phase q θ θ' ^ 2 / 2) ∧
      Canonical.q G.phase q θ θ' < 0 ∧ 0 < Canonical.sinSq G.phase q θ θ' ∧
      Canonical.sinSq G.phase q θ θ' =
        (1 + Canonical.s G.phase q θ θ') * |Canonical.q G.phase q θ θ'| := by
  have hK := zero_lt_one.trans_le (one_le_K (κ := κ))
  have hg := P.gap_pos
  have h₀ : 2 * P.δ ≤ P.gap / 2 := by
    have h := P.cap_ratio.1.le.trans P.cap_ratio.2
    rw [div_le_iff₀ hg] at h
    linarith
  have h₁ : P.gap / 2 ≤ ‖θ.val - θ'.val‖ := by
    have h₂ := P.mem_B.mp hθ
    have h₃ := P.mem_B.mp hθ'
    have h₄ : P.gap ≤ ‖(P.ν 0).val - θ.val‖ + ‖θ.val - θ'.val‖ + ‖θ'.val - (P.ν 1).val‖ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ θ'.val _).trans ?_
      exact add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ θ.val _) _
    rw [norm_sub_rev] at h₂
    linarith
  have h₂ : P.gap / (2 * κ.K) ≤ Canonical.gap G.phase q θ θ' := by
    refine le_trans ?_ (P.chord q hq θ (Or.inl hθ) θ' (Or.inr hθ')).1
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hK).le)
    field_simp
  have h₃ : 0 < Canonical.gap G.phase q θ θ' :=
    (div_pos hg (mul_pos two_pos hK)).trans_le h₂
  have h₄ := (G.s_eq hq θ θ').2
  have h₅ : Canonical.q G.phase q θ θ' < 0 := by
    rw [h₄]
    exact neg_neg_of_pos (by positivity)
  have h₆ : Canonical.sinSq G.phase q θ θ' =
      (1 + Canonical.s G.phase q θ θ') * |Canonical.q G.phase q θ θ'| := by
    rw [abs_of_neg h₅]
    change 1 - Canonical.s G.phase q θ θ' ^ 2 =
      (1 + Canonical.s G.phase q θ θ') * -(Canonical.s G.phase q θ θ' - 1)
    ring
  refine ⟨h₂,h₄,h₅,?_,h₆⟩
  rw [h₆]
  exact mul_pos (by linarith [P.sign q hq θ hθ θ' hθ']) (abs_pos.mpr h₅.ne)

end GeometryPair

end Curvature.Aggregation.CapInputs
