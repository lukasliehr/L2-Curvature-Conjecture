import Curvature.ReferenceLapse.Low.Testing

/-!
# Testing a Poisson equation with a divergence source

For `st:round5-TE:weak-endpoint`. Let `Δw = δF + G` with smooth `w`, `F`, `G`, and let `v` be the
Green inverse of `s`. The equation of `v` is tested with `χw`, and `dv` with the compact covectors
`χF` and `w dχ`. This gives
`∫ χ(sw - ⟨dv,F⟩ + vG) = ∫ (2w⟨dv,dχ⟩ + v⟨F,dχ⟩ + vwΔχ)`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open Green (CompactCovector Covector SmoothCovector Source inverse pair sharp)
open Harmonic (X laplacian volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound covector)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] {χ w : M → ℝ} {q F : Covector M}

/-- A smooth multiple of a smooth covector field is smooth. -/
theorem smooth_smul (hχ : ContMDiff I ℝ₀ ∞ χ) (hq : SmoothCovector q) :
    SmoothCovector fun x => χ x • q x := fun c hc i =>
  (contMDiffOn_iff_contDiffOn.mp (hχ.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas hc))).mul (hq c hc i)

theorem compact_smul (hχ : ContMDiff I ℝ₀ ∞ χ) (hc : HasCompactSupport χ)
    (hq : SmoothCovector q) : CompactCovector fun x => χ x • q x := by
  refine ⟨smooth_smul hχ hq,hc.isCompact.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => subset_closure fun h => hx ?_) (isClosed_tsupport _))⟩
  rw [h,zero_smul]

/-- The pairing with a multiple of a covector field. -/
theorem pair_smul (g : BilinearField I M) (p q : Covector M) (a : M → ℝ) (x : M) :
    pair g p (fun x => a x • q x) x = a x * pair g p q x := by
  change p x ((g x).inverse (a x • q x)) = a x * p x ((g x).inverse (q x))
  rw [map_smul,map_smul,smul_eq_mul]

variable [IsManifold I ∞ M] {g : BilinearField I M} (hg : IsRiemannian I g)

/-- The product rule `δ(χq) = χ δq + dχ(q♯)`. -/
theorem delta_smul (hχ : ContMDiff I ℝ₀ ∞ χ) (hq : SmoothCovector q) (x : M) :
    Green.delta hg (fun x => χ x • q x) x =
      χ x * Green.delta hg q x + mvfderiv I χ x (sharp g q x) := by
  haveI : Module.Finite ℝ (TangentSpace I x) := inferInstanceAs (Module.Finite ℝ X)
  have he : sharp g (fun x => χ x • q x) = χ • sharp g q := by
    funext y
    change (g y).inverse (χ y • q y) = χ y • (g y).inverse (q y)
    rw [map_smul]
  have h : (hg.toSmoothMetric.vectorDerivative (χ • sharp g q) x).toLinearMap =
      (mvfderiv I χ x).toLinearMap.smulRight (sharp g q x) +
        χ x • (hg.toSmoothMetric.vectorDerivative (sharp g q) x).toLinearMap := by
    apply LinearMap.ext
    intro v
    let V : TangentField X M := fun _ => (v : X)
    exact hg.toSmoothMetric.cov_leibniz V ((hq.sharp_smooth hg x).mdifferentiableAt (by simp))
      (hχ.mdifferentiable (by simp) x)
  rw [Green.delta,he,SmoothMetric.divergence,h,map_add,map_smul,LinearMap.trace_smulRight,
    smul_eq_mul,add_comm]
  rfl

theorem laplacian_continuous (hw : ContMDiff I ℝ₀ ∞ w) : Continuous (laplacian hg w) := by
  have hG : ContMDiff I (I).tangent 1 (T% (gradient I g w)) :=
    contMDiffOn_univ.mp (Harmonic.gradient_regular hg.toSmoothMetric isOpen_univ
      (hw.contMDiffOn.of_le (by simpa using ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)))
  exact hg.toSmoothMetric.divergence_continuous hG

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {hg} {S : ℝ} (h : SobolevBound hg S) (s : Source hg)

local notation "ν" => volumeMeasure hg
set_option quotPrecheck false in
local notation "U" => (inverse h s).value
set_option quotPrecheck false in
local notation "dU" => covector (inverse h s)

/-- **The tested identity** for `Δw = δF + G` and the Green inverse `U` of `s`. -/
theorem poisson_tested (hχ : ContMDiff I ℝ₀ ∞ χ) (hc : HasCompactSupport χ)
    (hw : ContMDiff I ℝ₀ ∞ w) (hF : SmoothCovector F) {G : M → ℝ} (hG : Continuous G)
    (he : ∀ x, laplacian hg w x = Green.delta hg F x + G x) :
    (∫ x, s x * (χ x * w x) ∂ν) =
      (∫ x, χ x * pair g dU F x ∂ν) - (∫ x, U x * (χ x * G x) ∂ν) +
      (2 * (∫ x, w x * pair g dU (mvfderiv I χ) x ∂ν) +
        (∫ x, U x * mvfderiv I χ x (sharp g F x) ∂ν) +
        ∫ x, U x * (w x * laplacian hg χ x) ∂ν) := by
  haveI : IsLocallyFiniteMeasure ν := (hg.toSmoothMetric.volumeMeasure_properties
    (EuclideanSpace.basisFun (Fin 3) ℝ)).1
  haveI : ENNReal.HolderConjugate 6 (6/5) :=
    ENNReal.HolderConjugate.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have im {f : M → ℝ} (hf : Continuous f) : Integrable (fun x => U x * (χ x * f x)) ν :=
    (Lp.memLp U).integrable_mul ((hχ.continuous.mul hf).memLp_of_hasCompactSupport hc.mul_right
      (p := 6/5))
  obtain ⟨j₁,j₂,-,e₀⟩ := ReferenceLapse.cut_identity h s hχ hc hw
  obtain ⟨-,i₁,e₁⟩ := Green.Energy.parts h (inverse h s) (compact_smul hχ hc hF)
  obtain ⟨-,i₂,e₂⟩ := Green.Energy.parts h (inverse h s)
    (ReferenceLapse.compact_cut hw hχ (hc.isCompact.inter_left (isClosed_tsupport w)))
  have cD : Continuous (Green.delta hg F) := (hF.delta_smooth hg).continuous
  -- `∫ U χ Δw = ∫ U χ δF + ∫ U χ G`
  have a₁ : (∫ x, U x * (χ x * laplacian hg w x) ∂ν) =
      (∫ x, U x * (χ x * Green.delta hg F x) ∂ν) + ∫ x, U x * (χ x * G x) ∂ν := by
    rw [← integral_add (im cD) (im hG)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change U x * (χ x * laplacian hg w x) = U x * (χ x * Green.delta hg F x) + U x * (χ x * G x)
    rw [he]
    ring
  -- `∫ U δ(χF) = ∫ U χ δF + ∫ U dχ(F♯)`
  have j₃ : Integrable (fun x => U x * mvfderiv I χ x (sharp g F x)) ν := by
    refine (i₁.sub (im cD)).congr (.of_forall fun x => ?_)
    change U x * Green.delta hg _ x - U x * (χ x * Green.delta hg F x) = _
    rw [delta_smul hg hχ hF]
    ring
  have a₂ : (∫ x, U x * Green.delta hg (fun x => χ x • F x) x ∂ν) =
      (∫ x, U x * (χ x * Green.delta hg F x) ∂ν) + ∫ x, U x * mvfderiv I χ x (sharp g F x) ∂ν := by
    rw [← integral_add (im cD) j₃]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change U x * Green.delta hg _ x = _
    rw [delta_smul hg hχ hF]
    ring
  -- `∫ U δ(w dχ) = ∫ U w Δχ + ∫ U dχ(∇w)`
  have hs (x : M) : mvfderiv I w x (gradient I g χ x) = mvfderiv I χ x (gradient I g w x) :=
    Green.pair_symm hg (mvfderiv I w) (mvfderiv I χ) x
  have a₃ : (∫ x, U x * Green.delta hg (fun x => w x • mvfderiv I χ x) x ∂ν) =
      (∫ x, U x * (w x * laplacian hg χ x) ∂ν) +
        ∫ x, U x * mvfderiv I χ x (gradient I g w x) ∂ν := by
    have j₄ : Integrable (fun x => U x * (w x * laplacian hg χ x)) ν := by
      refine (i₂.sub j₂).congr (.of_forall fun x => ?_)
      change U x * Green.delta hg _ x - U x * _ = _
      rw [ReferenceLapse.delta_cut hg hw hχ,hs]
      ring
    rw [← integral_add j₄ j₂]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change U x * Green.delta hg _ x = _
    rw [ReferenceLapse.delta_cut hg hw hχ,hs]
    ring
  have b₁ := integral_congr_ae (μ := ν) (.of_forall (pair_smul g dU F χ))
  have b₂ := integral_congr_ae (μ := ν) (.of_forall (pair_smul g dU (mvfderiv I χ) w))
  rw [b₁] at e₁
  rw [b₂] at e₂
  linarith only [e₀,e₁,e₂,a₁,a₂,a₃]

end Curvature.Cartan.Remainder
