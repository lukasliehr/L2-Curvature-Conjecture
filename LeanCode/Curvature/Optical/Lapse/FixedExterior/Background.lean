import Curvature.Alignment.MatrixRoots
import Curvature.Analysis.Operator
import Curvature.Measure.Completion
import Curvature.Measure.Dilation
import Curvature.Measure.Representative
import Curvature.Optical.Lapse.FixedExterior.Products
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Background results for the exterior estimates

Remark `st:lapse:fixed-exterior:background`. The items collect the chain and product rules on
subsets, the derivative of `e^{iΦ}`, Tonelli's and Fubini's theorems with measurable section
integrals, the volume of balls, the inverse matrix root, Hölder's inequality on bounded intervals,
dilations, Borel representatives and integration by parts in one direction.
-/

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Topology ComplexConjugate

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior.Background

/-! ## Item (1): differentiation -/

section Calculus
variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set V} {W : Set E}
    {k : ℕ∞ω}

/-- The chain rule in the class `C^k` on subsets. -/
theorem chain {A : E → F} {f : V → E} (hA : ContDiffOn ℝ k A W) (hf : ContDiffOn ℝ k f D)
    (hm : MapsTo f D W) : ContDiffOn ℝ k (A ∘ f) D := hA.comp hf hm

/-- Products of two real or two complex scalars of class `C^k` on a subset. -/
theorem products : (∀ {f g : V → ℝ}, ContDiffOn ℝ k f D → ContDiffOn ℝ k g D →
      ContDiffOn ℝ k (fun x => f x * g x) D) ∧
    ∀ {f g : V → ℂ}, ContDiffOn ℝ k f D → ContDiffOn ℝ k g D →
      ContDiffOn ℝ k (fun x => f x * g x) D :=
  ⟨fun hf hg => hf.mul hg,fun hf hg => hf.mul hg⟩

/-- The class `C^k` on a subset is a local condition. -/
theorem locality {f : V → E} {ι : Type*} {U : ι → Set V} (hU : ∀ i, IsOpen (U i))
    (hc : D ⊆ ⋃ i, U i) (hf : ∀ i, ContDiffOn ℝ k f (D ∩ U i)) : ContDiffOn ℝ k f D :=
  contDiffOn_of_locally_contDiffOn fun x hx => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
    exact ⟨U i,hU i,hi,hf i⟩

/-- The derivative of the exponential of a complex function of a real variable. -/
theorem exponential {v : ℝ → ℂ} {v' : ℂ} {s : ℝ} (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s => Complex.exp (v s)) (Complex.exp (v s) * v') s := hv.cexp

/-- The derivatives of a real phase on a line, of `iφ` and of `e^{iφ}`. -/
theorem line_phase {φ : ℝ → ℝ} {φ' s : ℝ} (hφ : HasDerivAt φ φ' s) :
    HasFDerivAt φ (ContinuousLinearMap.toSpanSingleton ℝ φ') s ∧
    (∀ h : ℝ, ContinuousLinearMap.toSpanSingleton ℝ φ' h = h * φ') ∧
    HasDerivAt (fun s => (φ s : ℂ)) (φ' : ℂ) s ∧
    HasDerivAt (fun s => Complex.I * (φ s : ℂ)) (Complex.I * φ') s ∧
    HasDerivAt (fun s => Complex.exp (Complex.I * (φ s : ℂ)))
      (Complex.I * φ' * Complex.exp (Complex.I * (φ s : ℂ))) s := by
  have h1 : HasDerivAt (fun s => (φ s : ℂ)) (φ' : ℂ) s := hφ.ofReal_comp
  have h2 : HasDerivAt (fun s => Complex.I * (φ s : ℂ)) (Complex.I * φ') s :=
    h1.const_mul Complex.I
  refine ⟨hφ.hasFDerivAt,fun h => ?_,h1,h2,?_⟩
  · rw [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  · rw [mul_comm (Complex.I * (φ' : ℂ))]
    exact exponential h2

/-- The coordinate derivative `∂_j e^{iΦ} = i(∂_jΦ)e^{iΦ}`, along any direction. -/
theorem phase_derivative {Φ : V → ℝ} {x : V} (hΦ : DifferentiableAt ℝ Φ x) (e : V) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (Φ (x + s • e) : ℂ)))
      (Complex.I * (fderiv ℝ Φ x e : ℂ) * Complex.exp (Complex.I * (Φ x : ℂ))) 0 ∧
    fderiv ℝ (fun y => Complex.exp (Complex.I * (Φ y : ℂ))) x e =
      Complex.I * (fderiv ℝ Φ x e : ℂ) * Complex.exp (Complex.I * (Φ x : ℂ)) := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have h0 : x + (0:ℝ) • e = x := by rw [zero_smul,add_zero]
  have h1 : HasDerivAt (fun s : ℝ => Φ (x + s • e)) (fderiv ℝ Φ x e) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := Φ) (f := fun s : ℝ => x + s • e) 0
      (h0.symm ▸ hΦ.hasFDerivAt) hl
  have h2 := (line_phase h1).2.2.2.2
  rw [h0] at h2
  refine ⟨h2,?_⟩
  have h3 : DifferentiableAt ℝ (fun y => Complex.exp (Complex.I * (Φ y : ℂ))) x :=
    ((Complex.ofRealCLM.differentiableAt.comp x hΦ).const_mul Complex.I).cexp
  have h4 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (Φ (x + s • e) : ℂ)))
      (fderiv ℝ (fun y => Complex.exp (Complex.I * (Φ y : ℂ))) x e) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun y => Complex.exp (Complex.I * (Φ y : ℂ)))
      (f := fun s : ℝ => x + s • e) 0 (h0.symm ▸ h3.hasFDerivAt) hl
  exact h4.unique h2

end Calculus

/-! ## Item (2): integration -/

section Integration
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `σ`-finite measure is `s`-finite. -/
theorem sigma_finite (μ : Measure X) [SigmaFinite μ] : SFinite μ := inferInstance

/-- Tonelli's theorem in the first order. -/
theorem tonelli [SFinite ν] {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    ∫⁻ z, f z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ := lintegral_prod f hf

/-- Tonelli's theorem in the reverse order. -/
theorem tonelli_reverse [SFinite μ] [SFinite ν] {f : X × Y → ℝ≥0∞}
    (hf : AEMeasurable f (μ.prod ν)) :
    ∫⁻ z, f z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν := lintegral_prod_symm f hf

/-- Product measurability gives a.e. measurability and measurable inner integrals. -/
theorem inner_integrals {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (∀ τ : Measure (X × Y), AEMeasurable f τ) ∧
    (∀ (ν : Measure Y) [SFinite ν], Measurable fun x => ∫⁻ y, f (x,y) ∂ν) ∧
    ∀ (μ : Measure X) [SFinite μ], Measurable fun y => ∫⁻ x, f (x,y) ∂μ :=
  ⟨fun _ => hf.aemeasurable,fun _ _ => hf.lintegral_prod_right',
    fun _ _ => hf.lintegral_prod_left'⟩

/-- The counting measure on a countable discrete index set. -/
theorem counting {ι : Type*} [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] :
    (⋃ i : ι, {i}) = univ ∧ (∀ i : ι, Measure.count ({i} : Set ι) < ⊤) ∧
    SigmaFinite (Measure.count : Measure ι) ∧
    ∀ f : ι → ℝ≥0∞, ∫⁻ i, f i ∂Measure.count = ∑' i, f i := by
  refine ⟨iUnion_of_singleton ι,fun i => ?_,inferInstance,lintegral_count⟩
  rw [Measure.count_singleton]
  exact ENNReal.one_lt_top

/-- Fubini's theorem for Bochner integrals, with the sections in both orders. -/
theorem fubini [SFinite μ] [SFinite ν] {f : X × Y → E} (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂μ.prod ν = ∫ x, ∫ y, f (x,y) ∂ν ∂μ ∧
    ∫ z, f z ∂μ.prod ν = ∫ y, ∫ x, f (x,y) ∂μ ∂ν ∧
    (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧ ∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ :=
  ⟨integral_prod f hf,integral_prod_symm f hf,hf.prod_right_ae,hf.prod_left_ae⟩

/-- The section integrals of a strongly measurable function are strongly measurable. -/
theorem section_integrals {f : X × Y → E} (hf : StronglyMeasurable f) :
    (∀ (ν : Measure Y) [SFinite ν], StronglyMeasurable fun x => ∫ y, f (x,y) ∂ν) ∧
    ∀ (μ : Measure X) [SFinite μ], StronglyMeasurable fun y => ∫ x, f (x,y) ∂μ :=
  ⟨fun _ _ => hf.integral_prod_right',fun _ _ => hf.integral_prod_left'⟩

/-- For complex functions Borel and strong measurability agree, so a Borel kernel has Borel
section integrals. -/
theorem complex_kernels : (∀ f : X → ℂ, StronglyMeasurable f ↔ Measurable f) ∧
    ∀ {f : X × Y → ℂ}, Measurable f →
      (∀ (ν : Measure Y) [SFinite ν], Measurable fun x => ∫ y, f (x,y) ∂ν) ∧
      ∀ (μ : Measure X) [SFinite μ], Measurable fun y => ∫ x, f (x,y) ∂μ :=
  ⟨fun _ => stronglyMeasurable_iff_measurable,fun hf =>
    ⟨fun _ _ => hf.stronglyMeasurable.integral_prod_right'.measurable,
      fun _ _ => hf.stronglyMeasurable.integral_prod_left'.measurable⟩⟩

/-- The integral of a function which is not integrable is zero. -/
theorem undefined {f : X → E} (hf : ¬ Integrable f μ) : ∫ x, f x ∂μ = 0 := integral_undef hf

/-- The product integral of a product of two complex functions. -/
theorem product_integral [SFinite μ] [SFinite ν] {f : X → ℂ} {g : Y → ℂ} (hf : Integrable f μ)
    (hg : Integrable g ν) : Integrable (fun z : X × Y => f z.1 * g z.2) (μ.prod ν) ∧
      ∫ z, f z.1 * g z.2 ∂μ.prod ν = (∫ x, f x ∂μ) * ∫ y, g y ∂ν :=
  ⟨hf.mul_prod hg,integral_prod_mul f g⟩

/-- Complex conjugation commutes with integration. -/
theorem conjugation (f : X → ℂ) : ∫ x, conj (f x) ∂μ = conj (∫ x, f x ∂μ) := integral_conj

/-- Dominated convergence. -/
theorem dominated {f : ℕ → X → E} {g : X → E} {b : X → ℝ} (hb : Integrable b μ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hl : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  tendsto_integral_of_dominated_convergence b hf hb hl hg

/-- The finite-dimensional targets of the applications are complete. -/
theorem complete_targets (𝕜 : Type*) [RCLike 𝕜] (G : Type*) [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G] : CompleteSpace G := FiniteDimensional.complete 𝕜 G

/-- Continuous maps on a real interval are strongly measurable. -/
theorem continuous_path {I : Set ℝ} [OrdConnected I] {G : Type*} [NormedAddCommGroup G]
    {f : I → G} (hf : Continuous f) : SecondCountableTopology I ∧ StronglyMeasurable f :=
  ⟨inferInstance,hf.stronglyMeasurable⟩

end Integration

/-! ## Item (4): balls -/

/-- The volume of a ball in three dimensions. -/
theorem ball_volume (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    volume (ball x R) = ENNReal.ofReal R ^ 3 * ENNReal.ofReal (4 * Real.pi / 3) ∧
    (0 < R → (volume (ball x R)).toReal = 4 * Real.pi * R ^ 3 / 3) := by
  have h : volume (ball x R) = ENNReal.ofReal R ^ 3 * ENNReal.ofReal (4 * Real.pi / 3) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    ring_nf
  refine ⟨h,fun hR => ?_⟩
  rw [h,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ## Item (5): matrices -/

section Matrix
open scoped Matrix.Norms.Frobenius MatrixOrder
open Alignment.MatrixRoots (cone invRoot invRoot_smooth invRoot_pos invRoot_sq)

/-- The inverse symmetric square root is smooth on the positive cone. -/
theorem root_smooth : ContDiffOn ℝ ∞ (invRoot (n := 3)) (cone 3) := invRoot_smooth 3

/-- The inverse symmetric square root `S = G^{-1/2}` is positive with `S² = G⁻¹` and `SᵀGS = 1`, so
its columns are orthonormal for `G`. -/
theorem root_columns {G : Einstein.Sym 3} (hG : G ∈ cone 3) :
    (invRoot G).PosDef ∧ invRoot G ^ 2 = G.val⁻¹ ∧
    (invRoot G).transpose * G.val * invRoot G = 1 ∧
    ∀ i j, (fun k => invRoot G k i) ⬝ᵥ G.val.mulVec (fun k => invRoot G k j) =
      if i = j then 1 else 0 := by
  have h1 := invRoot_pos hG
  have h2 := invRoot_sq hG
  have h3 : (invRoot G).transpose = invRoot G := Matrix.isHermitian_iff_isSymm.mp h1.isHermitian
  have hu : IsUnit (invRoot G).det := isUnit_iff_ne_zero.mpr h1.det_pos.ne'
  have hg : IsUnit G.val.det :=
    isUnit_iff_ne_zero.mpr (show G.val.PosDef from hG).det_pos.ne'
  have h4 : (invRoot G).transpose * G.val * invRoot G = 1 := by
    have h5 : invRoot G * (invRoot G * G.val * invRoot G) = invRoot G := by
      rw [← mul_assoc,← mul_assoc,← sq,h2,Matrix.nonsing_inv_mul _ hg,one_mul]
    rw [h3]
    calc invRoot G * G.val * invRoot G
        = (invRoot G)⁻¹ * (invRoot G * (invRoot G * G.val * invRoot G)) := by
          rw [← mul_assoc (invRoot G)⁻¹,Matrix.nonsing_inv_mul _ hu,one_mul]
      _ = 1 := by rw [h5,Matrix.nonsing_inv_mul _ hu]
  refine ⟨h1,h2,h4,fun i j => ?_⟩
  have h6 := congrFun (congrFun h4 i) j
  rw [Matrix.one_apply] at h6
  rw [← h6,mul_assoc]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Matrix.mulVec]

/-- The determinant over the six permutations of three indices. -/
theorem determinant (G : Matrix (Fin 3) (Fin 3) ℝ) :
    G.det = ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • ∏ i, G (σ i) i ∧
    Fintype.card (Equiv.Perm (Fin 3)) = 6 :=
  ⟨Matrix.det_apply G,by rw [Fintype.card_perm,Fintype.card_fin]; rfl⟩

end Matrix

/-! ## Item (9): Hölder's inequality -/

section Holder
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {𝕜 : Type*} [RCLike 𝕜]

/-- Hölder's inequality for real or complex functions. -/
theorem holder {p q r : ℝ≥0∞} (h : p⁻¹ + q⁻¹ = r⁻¹) {f g : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  haveI : ENNReal.HolderTriple p q r := ⟨h⟩
  exact eLpNorm_smul_le_mul_eLpNorm (φ := f) (f := g) hg hf

/-- The `L²` norm of an indicator. -/
theorem indicator_norm {B : Set X} (hB : MeasurableSet B) (hμ : μ B < ⊤) :
    eLpNorm (B.indicator fun _ => (1:𝕜)) 2 μ = μ B ^ (1/2:ℝ) ∧
    MemLp (B.indicator fun _ => (1:𝕜)) 2 μ := by
  refine ⟨?_,memLp_indicator_const 2 hB 1 (.inr hμ.ne)⟩
  rw [eLpNorm_indicator_const hB two_ne_zero ENNReal.ofNat_ne_top,enorm_one,one_mul,
    ENNReal.toReal_ofNat]

/-- On an interval of finite length `S`, also for `S = 0`, and on every set of volume `S`, the
constant one has the `L²` norm `S^{1/2}` and `‖w‖₁ ≤ S^{1/2}‖w‖₂`. -/
theorem interval_holder {I : Set ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hI : volume I = ENNReal.ofReal S) :
    eLpNorm (fun _ : ℝ => (1:𝕜)) 2 (volume.restrict I) = ENNReal.ofReal (S ^ (1/2:ℝ)) ∧
    ∀ {w : ℝ → 𝕜}, MemLp w 2 (volume.restrict I) → MemLp w 1 (volume.restrict I) ∧
      eLpNorm w 1 (volume.restrict I) ≤
        ENNReal.ofReal (S ^ (1/2:ℝ)) * eLpNorm w 2 (volume.restrict I) := by
  have h1 : eLpNorm (fun _ : ℝ => (1:𝕜)) 2 (volume.restrict I) =
      ENNReal.ofReal (S ^ (1/2:ℝ)) := by
    rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,Measure.restrict_apply_univ,hI,
      enorm_one,one_mul,ENNReal.toReal_ofNat,ENNReal.ofReal_rpow_of_nonneg hS (by norm_num)]
  refine ⟨h1,fun {w} hw => ?_⟩
  have h2 : eLpNorm w 1 (volume.restrict I) ≤
      ENNReal.ofReal (S ^ (1/2:ℝ)) * eLpNorm w 2 (volume.restrict I) := by
    have h3 := holder (𝕜 := 𝕜) (p := 2) (q := 2) (r := 1) (μ := volume.restrict I)
      (by rw [ENNReal.inv_two_add_inv_two,inv_one]) (f := fun _ => 1) (g := w)
      aestronglyMeasurable_const hw.aestronglyMeasurable
    simp only [one_mul] at h3
    rwa [h1] at h3
  exact ⟨⟨hw.aestronglyMeasurable,h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2)⟩,h2⟩

end Holder

/-! ## Item (19): dilations and representatives -/

section Dilation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The factor `R^d` of the substitution `x = b + Rz`. -/
theorem dilation (b : E) {R : ℝ} (hR : 0 < R) :
    (∀ s : Set E, μ ((fun z => b + R • z) '' s) = ENNReal.ofReal (R ^ finrank ℝ E) * μ s) ∧
    (∀ f : E → ℝ≥0∞, ∫⁻ x, f x ∂μ =
      ENNReal.ofReal (R ^ finrank ℝ E) * ∫⁻ z, f (b + R • z) ∂μ) ∧
    ∀ {f : E → ℂ}, Integrable f μ → Integrable (fun z => f (b + R • z)) μ ∧
      ∫ x, f x ∂μ = (R ^ finrank ℝ E : ℝ) • ∫ z, f (b + R • z) ∂μ := by
  have hd : 0 < R ^ finrank ℝ E := by positivity
  have hi : (fun z => b + R • z) '' (univ : Set E) = univ := by
    rw [image_univ]
    refine Function.Surjective.range_eq fun x => ⟨R⁻¹ • (x - b),?_⟩
    rw [smul_inv_smul₀ hR.ne',add_sub_cancel]
  refine ⟨fun s => dilation_image μ b hR s,fun f => ?_,fun {f} hf => ?_⟩
  · have h := dilation_lintegral (μ := μ) (b := b) hR univ f
    rw [hi,Measure.restrict_univ] at h
    rw [h,← mul_assoc,← ENNReal.ofReal_mul hd.le,mul_inv_cancel₀ hd.ne',ENNReal.ofReal_one,
      one_mul]
  · have h := dilation_integral (μ := μ) (b := b) hR univ (f := f)
      (by rw [hi]; exact hf.integrableOn)
    rw [hi,Measure.restrict_univ,integrableOn_univ] at h
    exact ⟨h.1,by rw [h.2,smul_inv_smul₀ hd.ne']⟩

end Dilation

section Representatives
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (𝕜 : Type*) [RCLike 𝕜]

/-- A function with values in a finite-dimensional space which is measurable for the completion has
a Borel representative. -/
theorem borel_representative {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [FiniteDimensional 𝕜 G] [MeasurableSpace G] [BorelSpace G] {f : X → G}
    (hf : Measurable[(inferInstance : MeasurableSpace (NullMeasurableSpace X μ))] f) :
    CompleteSpace G ∧ SecondCountableTopology G ∧ ∃ g : X → G, Measurable g ∧ f =ᵐ[μ] g := by
  haveI := FiniteDimensional.proper 𝕜 G
  haveI : SecondCountableTopology G := inferInstance
  exact ⟨FiniteDimensional.complete 𝕜 G,this,exists_measurable_representative hf⟩

variable {𝕜} in
/-- Every scalar class in `L^p` has a Borel representative. -/
theorem class_representative {p : ℝ≥0∞} (f : Lp 𝕜 p μ) :
    ∃ g : X → 𝕜, Measurable g ∧ MemLp g p μ ∧ (f : X → 𝕜) =ᵐ[μ] g :=
  ⟨f,(Lp.stronglyMeasurable f).measurable,Lp.memLp f,.rfl⟩

end Representatives

/-! ## Item (22): integration by parts -/

section Parts
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The volume is an additive Haar measure and `(1 + |z|)^{-r}` is integrable for `r > dim E`. -/
theorem bracket : (volume : Measure E).IsAddHaarMeasure ∧ ∀ {r : ℝ}, (finrank ℝ E : ℝ) < r →
    Integrable (fun z : E => (1 + ‖z‖) ^ (-r)) :=
  ⟨inferInstance,fun hr => integrable_one_add_norm hr⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Fréchet derivative is zero where the function is not differentiable. -/
theorem zero_convention {f : E → ℂ} {x : E} (hf : ¬ DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ f x v = 0 := by rw [fderiv_zero_of_not_differentiableAt hf,zero_apply]

/-- Integration by parts in one direction for complex functions. -/
theorem parts {f g : E → ℂ} {v : E} (hf : ∀ x ∈ tsupport g, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ tsupport f, DifferentiableAt ℝ g x)
    (h₁ : Integrable fun x => fderiv ℝ f x v * g x)
    (h₂ : Integrable fun x => f x * fderiv ℝ g x v) (h₃ : Integrable fun x => f x * g x) :
    ∫ x, f x * fderiv ℝ g x v = -∫ x, fderiv ℝ f x v * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃ hf hg

end Parts

end Curvature.Optical.Lapse.FixedExterior.Background
