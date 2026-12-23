import Curvature.ProductSlab.Impulse.CutIntegral
import Curvature.ProductSlab.RadialCap.Operators
import Curvature.ProductSlab.RadialIntegral.Sections

/-!
# Cut radial integrals in the bulk

Lemma `st:fd161-2:radial-integral`. For an integrable family `f(γ)` in the weighted space W with
measurable births and signs, the kernel `1_{r(γ) ≤ t ≤ b} P_{Y,j,σ(γ)}f(γ)(y,ω)` is measurable in
all variables for every joint representative of `𝒫f(γ)`. At almost every label its norm over the
cylinder and the sphere is bounded by the operator `P_{Y,j,σ}`. The Cauchy-Schwarz inequality on the
sphere gives the integrated norm of the sections, and Fubini's theorem the angle-first integrals.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms.Radial (W product transform)
open Fourier.ProductL2 (slice)
open Impulse (coeffL coeffL_ae)
open Wave (Point)
open Wave.Normal

section Window

/-- The indicator of `s ≤ t ≤ b`. -/
def windowMask (s b t : ℝ) : ℂ := if s ≤ t ∧ t ≤ b then 1 else 0

theorem windowMask_norm (s b t : ℝ) : ‖windowMask s b t‖ ≤ 1 := by
  unfold windowMask
  split_ifs <;> simp

theorem windowMask_joint (b : ℝ) : Measurable fun z : ℝ × ℝ => windowMask z.1 b z.2 :=
  Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)) measurable_const measurable_const

variable {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] {μ : Measure Y} {τ : Measure Θ}
    {t : Y → ℝ}

/-- The cut `1_{s ≤ t ≤ b} g` of a class in `L²`. -/
def windowed (t : Y → ℝ) (s b : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  coeffL (𝕜 := ℂ) fun y => windowMask s b (t y)

theorem windowed_ae (ht : Measurable t) (s b : ℝ) (g : Lp ℂ 2 μ) :
    windowed t s b g =ᵐ[μ] fun y => windowMask s b (t y) * g y :=
  coeffL_ae (𝕜 := ℂ) (memLp_top_of_bound ((windowMask_joint b).comp
    (measurable_const.prodMk ht)).aestronglyMeasurable 1
      (.of_forall fun _ => windowMask_norm _ _ _)) g

theorem windowed_le (ht : Measurable t) (s b : ℝ) (g : Lp ℂ 2 μ) : ‖windowed t s b g‖ ≤ ‖g‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [windowed_ae ht s b g] with y hy
  rw [hy,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (windowMask_norm _ _ _)

/-- The cut in the first factor commutes with the integral over the second factor. -/
theorem partial_windowed [IsFiniteMeasure τ] (ht : Measurable t) (s b : ℝ)
    (g : Lp ℂ 2 (μ.prod τ)) : partialIntegral μ τ (windowed (fun z => t z.1) s b g) =
      windowed t s b (partialIntegral μ τ g) := by
  refine Lp.ext ((partialIntegral_ae (windowed_ae (ht.comp measurable_fst) s b g)).trans ?_)
  filter_upwards [windowed_ae ht s b (partialIntegral μ τ g),
    partialIntegral_ae (μ := μ) (τ := τ) (EventuallyEq.refl _ g)] with y h₁ h₂
  rw [h₁,h₂]
  exact integral_const_mul (windowMask s b (t y)) _

end Window

namespace Product

variable {S : ℝ} (P : Product S) {Γ : Type*}

/-- The kernel `H(γ,ω,y) = 1_{r(γ) ≤ t(y) ≤ b} i(e_ju_{σ(γ),ω})(y) G(γ,ω,u_{σ(γ),ω}(y))`. -/
def cutKernel (j : Fin 4) (r : Γ → ℝ) (b : ℝ) (ε : Γ → Sign) (G : Γ × (Sphere × ℝ) → ℂ)
    (z : (Γ × Sphere) × Point 3) : ℂ :=
  windowMask (r z.1.1) b z.2.1 *
    (P.weight j (ε z.1.1) (z.2,z.1.2) * G (z.1.1,P.level (ε z.1.1) (z.2,z.1.2)))

instance (L : ℝ) : SeparableSpace (Lp ℝ 2 (P.volumeOn (Impulse.cylinder S L))) := by
  letI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  infer_instance

variable {P} [MeasurableSpace Γ] {ν : Measure Γ} {r : Γ → ℝ} {ε : Γ → Sign}
    {f : Γ → W} {G : Γ × (Sphere × ℝ) → ℂ}

namespace Eikonal

variable (H : P.Eikonal) (L : ℝ) (b : ℝ) (j : Fin 4)
include H

theorem kernel_measurable [SFinite ν] (hr : Measurable r) (hε : Measurable ε) (hG : Measurable G) :
    AEStronglyMeasurable (P.cutKernel j r b ε G)
      ((ν.prod Angular.σ).prod (P.volumeOn (Impulse.cylinder S L))) := by
  have hq : Measure.QuasiMeasurePreserving (fun z : (Γ × Sphere) × Point 3 => (z.2,z.1.2))
      ((ν.prod Angular.σ).prod (P.volumeOn (Impulse.cylinder S L))) (P.capVolume L) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.comp
      (QuasiMeasurePreserving.prodMap (Measure.quasiMeasurePreserving_snd (μ := ν)
        (ν := Angular.σ)) (Measure.QuasiMeasurePreserving.id _))
  have hγ : Measurable fun z : (Γ × Sphere) × Point 3 => z.1.1 := measurable_fst.comp measurable_fst
  let K (s : Sign) (z : (Γ × Sphere) × Point 3) : ℂ := windowMask (r z.1.1) b z.2.1 *
    (P.weight j s (z.2,z.1.2) * G (z.1.1,P.level s (z.2,z.1.2)))
  have hs (s : Sign) : AEStronglyMeasurable (K s)
      ((ν.prod Angular.σ).prod (P.volumeOn (Impulse.cylinder S L))) := by
    refine ((windowMask_joint b).comp ((hr.comp hγ).prodMk
      (measurable_fst.comp measurable_snd))).aestronglyMeasurable.mul
        (((H.weighted s L j).weight.comp_quasiMeasurePreserving hq).mul ?_)
    exact (hG.comp_aemeasurable (hγ.aemeasurable.prodMk
      ((H.level_measurable s L).comp_quasiMeasurePreserving hq))).aestronglyMeasurable
  have he : P.cutKernel j r b ε G = fun z => ∑ s : Sign,
      ((fun z : (Γ × Sphere) × Point 3 => ε z.1.1) ⁻¹' {s}).indicator (K s) z := by
    funext z
    refine (Eq.trans (Finset.sum_eq_single (f := fun s : Sign =>
      ((fun z : (Γ × Sphere) × Point 3 => ε z.1.1) ⁻¹' {s}).indicator (K s) z) (ε z.1.1)
        (fun s _ hs => indicator_of_notMem (a := z) (fun h : ε z.1.1 = s => hs h.symm) (K s))
        (fun h => absurd (Finset.mem_univ _) h)) ?_).symm
    exact indicator_of_mem (a := z) (by exact rfl) (K (ε z.1.1))
  rw [he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun s _ =>
    (hs s).indicator ((hε.comp hγ) (measurableSet_singleton s))

omit [MeasurableSpace Γ] in
/-- The kernel at a label is the cut of `P_{Y,j,σ(γ)}f(γ)`. -/
theorem kernel_cap {γ : Γ} (he : transform (f γ) =ᵐ[product] fun z => G (γ,z)) :
    windowed (fun z => z.1.1) (r γ) b (H.cap (ε γ) L j (f γ)) =ᵐ[P.capVolume L]
      fun z => P.cutKernel j r b ε G ((γ,z.2),z.1) := by
  filter_upwards [windowed_ae (t := fun z : Point 3 × Sphere => z.1.1)
    (measurable_fst.comp measurable_fst) (r γ) b (H.cap (ε γ) L j (f γ)),
    H.cap_ae (ε γ) L j he] with z h₁ h₂
  rw [h₁,h₂]
  rfl

omit [MeasurableSpace Γ] in
/-- The norm of the kernel at a label over the sphere and the cylinder. -/
theorem kernel_norm {D : ℝ}
    (hD : ∀ (j : Fin 4) (ε : Sign) (f : W), √(4 * π) * ‖H.cap ε L j f‖ ≤ D * ‖f‖) {γ : Γ}
    (he : transform (f γ) =ᵐ[product] fun z => G (γ,z)) :
    AEStronglyMeasurable (fun z : Sphere × Point 3 => P.cutKernel j r b ε G ((γ,z.1),z.2))
      (Angular.σ.prod (P.volumeOn (Impulse.cylinder S L))) ∧
    Angular.σ univ ^ (1/2:ℝ) * eLpNorm (fun z : Sphere × Point 3 =>
      P.cutKernel j r b ε G ((γ,z.1),z.2)) 2 (Angular.σ.prod (P.volumeOn (Impulse.cylinder S L))) ≤
        ENNReal.ofReal (D * ‖f γ‖) := by
  have hc := H.kernel_cap (r := r) (ε := ε) L b j he
  have hm : AEStronglyMeasurable (fun z : Point 3 × Sphere =>
      P.cutKernel j r b ε G ((γ,z.2),z.1)) (P.capVolume L) :=
    (Lp.aestronglyMeasurable _).congr hc
  refine ⟨hm.prod_swap,?_⟩
  have hn := (swap_norm hm).trans (eLpNorm_congr_ae hc).symm
  rw [← ENNReal.ofReal_toReal (Lp.memLp _).2.ne,← Lp.norm_def] at hn
  rw [hn,Angular.sphere_mass_ennreal,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (windowed_le
    (measurable_fst.comp measurable_fst) _ _ _) (Real.sqrt_nonneg _)).trans (hD j (ε γ) (f γ)))

omit [MeasurableSpace Γ] in
/-- The angular integral of the sections at a label is the cut of `M_{Y,j,σ(γ)}f(γ)`. -/
theorem kernel_angle {γ : Γ} (he : transform (f γ) =ᵐ[product] fun z => G (γ,z)) :
    ∫ θ, slice (P.volumeOn (Impulse.cylinder S L)) (P.cutKernel j r b ε G) (γ,θ) ∂Angular.σ =
      windowed Prod.fst (r γ) b (H.capIntegral (ε γ) L j (f γ)) := by
  have hc := H.kernel_cap (r := r) (ε := ε) L b j he
  have hm : AEStronglyMeasurable (fun z : Point 3 × Sphere =>
      P.cutKernel j r b ε G ((γ,z.2),z.1)) (P.capVolume L) :=
    (Lp.aestronglyMeasurable _).congr hc
  exact (angle_first (k := fun z : Sphere × Point 3 => P.cutKernel j r b ε G ((γ,z.1),z.2))
    hm.prod_swap hc).2.trans (partial_windowed measurable_fst _ _ _)

end Eikonal

end Product

/-- Lemma `st:fd161-2:radial-integral`. Here D is any constant `D_Q` with the joint operator bound
of `radial_cap`, and `cutKernel` is the function `H(γ,ω,y)` for the joint representative G of
`𝒫f(γ)`. The births, the upper cut b and the total mass of ν are arbitrary. The clauses are the
measurability of H, the square integrability of almost all sections, the Bochner integrability with
the integrated norm, the independence of the version G, the angle-first Bochner integral, the
scalar integrals almost everywhere on the cylinder, and the bound of the absolute integral. -/
theorem radial_integral {S : ℝ} {P : Product S} (H : P.Eikonal) (L : ℝ) {D : ℝ}
    (hD : ∀ (j : Fin 4) (ε : Sign) (f : W), √(4 * π) * ‖H.cap ε L j f‖ ≤ D * ‖f‖)
    {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ} [SigmaFinite ν] {r : Γ → ℝ}
    (hr : Measurable r) {ε : Γ → Sign} (hε : Measurable ε) {f : Γ → W} (hf : Integrable f ν)
    (b : ℝ) (j : Fin 4) {G : Γ × (Sphere × ℝ) → ℂ} (hG : Measurable G)
    (he : ∀ᵐ γ ∂ν, transform (f γ) =ᵐ[product] fun z => G (γ,z)) :
    let μ := P.volumeOn (Impulse.cylinder S L)
    let K := P.cutKernel j r b ε G
    AEStronglyMeasurable K ((ν.prod Angular.σ).prod μ) ∧
    (∀ᵐ w ∂ν.prod Angular.σ, MemLp (fun y => K (w,y)) 2 μ) ∧
    (Integrable (slice μ K) (ν.prod Angular.σ) ∧
      ∫ w, ‖slice μ K w‖ ∂ν.prod Angular.σ ≤ D * ∫ γ, ‖f γ‖ ∂ν) ∧
    (∀ G' : Γ × (Sphere × ℝ) → ℂ, Measurable G' →
      (∀ᵐ γ ∂ν, transform (f γ) =ᵐ[product] fun z => G' (γ,z)) →
        K =ᵐ[(ν.prod Angular.σ).prod μ] P.cutKernel j r b ε G' ∧
        slice μ K =ᵐ[ν.prod Angular.σ] slice μ (P.cutKernel j r b ε G')) ∧
    (Integrable (fun γ => windowed Prod.fst (r γ) b (H.capIntegral (ε γ) L j (f γ))) ν ∧
      ∫ w, slice μ K w ∂ν.prod Angular.σ =
        ∫ γ, windowed Prod.fst (r γ) b (H.capIntegral (ε γ) L j (f γ)) ∂ν) ∧
    ((∀ᵐ y ∂μ, Integrable (fun w => K (w,y)) (ν.prod Angular.σ)) ∧
      ⇑(∫ w, slice μ K w ∂ν.prod Angular.σ) =ᵐ[μ]
        fun y => ∫ γ, ∫ θ, K ((γ,θ),y) ∂Angular.σ ∂ν) ∧
    (∀ᵐ y ∂μ, ∫⁻ γ, ∫⁻ θ, ‖K ((γ,θ),y)‖ₑ ∂Angular.σ ∂ν < ⊤) ∧
      eLpNorm (fun y => ∫⁻ γ, ∫⁻ θ, ‖K ((γ,θ),y)‖ₑ ∂Angular.σ ∂ν) 2 μ ≤
        ENNReal.ofReal (D * ∫ γ, ‖f γ‖ ∂ν) := by
  intro μ K
  have hK : AEStronglyMeasurable K ((ν.prod Angular.σ).prod μ) :=
    H.kernel_measurable L b j hr hε hG
  have hb : ∫⁻ w, eLpNorm (fun y => K (w,y)) 2 μ ∂ν.prod Angular.σ ≤
      ENNReal.ofReal (D * ∫ γ, ‖f γ‖ ∂ν) := by
    refine (parameter_bound hK (N := fun γ => ENNReal.ofReal (D * ‖f γ‖))
      (he.mono fun γ h => (H.kernel_norm L b j hD h).2)).trans_eq ?_
    rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hf.norm.const_mul D)
      (.of_forall fun γ => (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans
        (hD j (ε γ) (f γ)))]
  have hs := integral_slices hK (hb.trans_lt ENNReal.ofReal_lt_top)
  have ha : ∀ᵐ γ ∂ν, ∫ θ, slice μ K (γ,θ) ∂Angular.σ =
      windowed Prod.fst (r γ) b (H.capIntegral (ε γ) L j (f γ)) :=
    he.mono fun γ h => H.kernel_angle L b j h
  have hP : 0 ≤ D * ∫ γ, ‖f γ‖ ∂ν := by
    rw [← integral_const_mul]
    exact integral_nonneg fun γ => (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans
      (hD j (ε γ) (f γ))
  have hy : ∀ᵐ y ∂μ, ∫⁻ w, ‖K (w,y)‖ₑ ∂ν.prod Angular.σ =
      ∫⁻ γ, ∫⁻ θ, ‖K ((γ,θ),y)‖ₑ ∂Angular.σ ∂ν :=
    hs.2.2.1.mono fun y h => lintegral_prod _ h.1.enorm
  refine ⟨hK,hs.1,⟨hs.2.1,?_⟩,fun G' hG' he' => ?_,⟨?_,?_⟩,⟨hs.2.2.1,?_⟩,?_,?_⟩
  · refine (ENNReal.ofReal_le_ofReal_iff hP).mp ?_
    rw [ofReal_integral_norm_eq_lintegral_enorm hs.2.1]
    exact (lintegral_mono fun w => slice_enorm_le K w).trans hb
  · have h : K =ᵐ[(ν.prod Angular.σ).prod μ] P.cutKernel j r b ε G' := by
      refine kernel_congr hK (H.kernel_measurable L b j hr hε hG') ?_
      filter_upwards [he,he'] with γ h₁ h₂
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        ((H.kernel_cap (r := r) (ε := ε) L b j h₁).symm.trans (H.kernel_cap L b j h₂))
    exact ⟨h,(Measure.ae_ae_of_ae_prod h).mono fun w hw => slice_congr hw⟩
  · exact hs.2.1.integral_prod_left.congr ha
  · exact (integral_prod _ hs.2.1).trans (integral_congr_ae ha)
  · filter_upwards [hs.2.2.2.1,hs.2.2.1] with y h₁ h₂
    rw [h₁]
    exact integral_prod _ h₂
  · filter_upwards [hs.2.2.2.2.1,hy] with y h₁ h₂
    exact h₂ ▸ h₁
  · exact (eLpNorm_congr_ae hy).symm.trans_le (hs.2.2.2.2.2.trans hb)

end Curvature.ProductSlab.FixedPhase
