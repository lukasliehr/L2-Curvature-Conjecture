import Curvature.Analysis.MatrixEstimates
import Curvature.Harmonic.Chart
import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Weighted.WeakCalculus.Integration

/-!
# A perturbed divergence on compact fields

Lemma `st:fd190-1:perturbation`. Let `F = G^{ab}∂_a w_b` for a field w compactly supported in an
open set and a matrix G with `|G - I| ≤ 1/2`. Two integrations by parts give the identity
`‖∂w‖² = ‖div w‖² + ½‖H‖²` for the curl H, and `div w - F` is at most half of `|∂w|`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.PerturbedDivergence

open Harmonic (X)
open Sobolev (CompactIn axis local_integration_by_parts)

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

variable {U : Set X} {w : X → Fin 3 → ℝ} {G : X → Matrix (Fin 3) (Fin 3) ℝ}

/-- The partial derivative `∂_a w_b`. -/
def partials (w : X → Fin 3 → ℝ) (a b : Fin 3) (x : X) : ℝ := fderiv ℝ (fun y => w y b) x (axis a)

/-- The array `(∂_a w_b)`. -/
def gradient (w : X → Fin 3 → ℝ) (x : X) : Mat := Matrix.of fun a b => partials w a b x

/-- The array `H_ab = ∂_a w_b - ∂_b w_a`. -/
def curl (w : X → Fin 3 → ℝ) (x : X) : Mat :=
  Matrix.of fun a b => partials w a b x - partials w b a x

/-- The divergence `∑ ∂_a w_a`. -/
def divergence (w : X → Fin 3 → ℝ) (x : X) : ℝ := ∑ a, partials w a a x

/-- The perturbed divergence `G^{ab}∂_a w_b`. -/
def perturbed (G : X → Mat) (w : X → Fin 3 → ℝ) (x : X) : ℝ := ∑ a, ∑ b, G x a b * partials w a b x

/-- A continuous function on U that vanishes off a compact subset is integrable on U. -/
theorem integrable_of_compact {V : Type*} [NormedAddCommGroup V] {K : Set X} {f : X → V}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContinuousOn f U)
    (h₀ : ∀ x ∈ U, x ∉ K → f x = 0) : IntegrableOn f U :=
  ((hf.mono hKU).integrableOn_compact hK).of_forall_sdiff_eq_zero hU.measurableSet
    fun x hx => h₀ x hx.1 hx.2

theorem square_size {V M : Type*} [NormedAddCommGroup V] [MeasurableSpace M] {μ : Measure M}
    {f : M → V} (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness),ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (x := ∫ x, ‖f x‖ ^ 2 ∂μ) (n := 2) (by positivity) (by decide)

section Support

variable (hU : IsOpen U) (hw : ∀ b, ContDiffOn ℝ 2 (fun x => w x b) U)

include hU hw in
theorem partials_contDiff (a b : Fin 3) : ContDiffOn ℝ 1 (partials w a b) U :=
  ((hw b).fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

include hU hw in
theorem partials_continuous (a b : Fin 3) : ContinuousOn (partials w a b) U :=
  (partials_contDiff hU hw a b).continuousOn

include hU in
theorem partials_zero {K : Set X} (hK : IsCompact K) (h₀ : ∀ x ∈ U, x ∉ K → w x = 0) {x : X}
    (hx : x ∈ U) (hxK : x ∉ K) (a b : Fin 3) : partials w a b x = 0 := by
  have he : (fun y => w y b) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(hU.sdiff hK.isClosed).mem_nhds ⟨hx,hxK⟩] with y hy
    rw [h₀ y hy.1 hy.2]
    rfl
  rw [partials,he.fderiv_eq,fderiv_const_apply]
  rfl

include hU hw in
/-- The second partial derivatives commute. -/
theorem partials_comm (a b c : Fin 3) {x : X} (hx : x ∈ U) :
    fderiv ℝ (partials w b c) x (axis a) = fderiv ℝ (partials w a c) x (axis b) := by
  have hc : ContDiffAt ℝ 2 (fun y => w y c) x := (hw c).contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ fun y => w y c) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (u v : X) : fderiv ℝ (fun y => fderiv ℝ (fun y => w y c) y u) x v =
      fderiv ℝ (fderiv ℝ fun y => w y c) x v u := by
    rw [fderiv_clm_apply hd (differentiableAt_const u)]
    simp
  refine (he _ _).trans (Eq.trans ?_ (he _ _).symm)
  exact hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _

include hU hw in
/-- Both integrations by parts together. -/
theorem integral_swap (hc : CompactIn U w) (a b : Fin 3) :
    ∫ x in U, partials w a b x * partials w b a x =
      ∫ x in U, partials w b b x * partials w a a x := by
  have hk : CompactIn U fun x => w x b := by
    obtain ⟨K,hK,hKU,h₀⟩ := hc
    exact ⟨K,hK,hKU,fun x hx hn => congrFun (h₀ x hx hn) b⟩
  have h₁ := (local_integration_by_parts (μ := volume) (axis a) hU ((hw b).of_le (by norm_num))
    (partials_contDiff hU hw b a) (.inl hk)).2.2
  have h₂ := (local_integration_by_parts (μ := volume) (axis b) hU ((hw b).of_le (by norm_num))
    (partials_contDiff hU hw a a) (.inl hk)).2.2
  have he : ∫ x in U, w x b * fderiv ℝ (partials w b a) x (axis a) =
      ∫ x in U, w x b * fderiv ℝ (partials w a a) x (axis b) :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by
      simp only [partials_comm hU hw a b a hx]
  exact neg_injective (h₁.symm.trans (he.trans h₂))

end Support

theorem gradient_square (x : X) : ‖gradient w x‖ ^ 2 = ∑ a, ∑ b, partials w a b x ^ 2 :=
  frobenius_norm_sq _

theorem curl_square (x : X) : ‖curl w x‖ ^ 2 =
    2 * ‖gradient w x‖ ^ 2 - 2 * ∑ a, ∑ b, partials w a b x * partials w b a x := by
  rw [gradient_square,curl,frobenius_norm_sq]
  simp only [Matrix.of_apply,Fin.sum_univ_three]
  ring

theorem divergence_square (x : X) :
    ‖divergence w x‖ ^ 2 = ∑ a, ∑ b, partials w b b x * partials w a a x := by
  rw [Real.norm_eq_abs,sq_abs,divergence]
  simp only [Fin.sum_univ_three]
  ring

/-- The difference `div w - F` contracts `∂w` with `I - G`. -/
theorem defect_le {x : X} (hG : ‖G x - 1‖ ≤ 1/2) :
    ‖divergence w x - perturbed G w x‖ ≤ 1/2 * ‖gradient w x‖ := by
  have he : divergence w x - perturbed G w x = ∑ p : Fin 3 × Fin 3,
      (1 - G x) p.1 p.2 * gradient w x p.1 p.2 := by
    rw [divergence,perturbed,Fintype.sum_prod_type]
    simp only [gradient,Matrix.of_apply,Fin.sum_univ_three,Matrix.sub_apply,Matrix.one_apply_eq]
    simp
    ring
  have hn (A : Mat) : √(∑ p : Fin 3 × Fin 3, A p.1 p.2 ^ 2) = ‖A‖ := by
    rw [Fintype.sum_prod_type,← frobenius_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  rw [he,Real.norm_eq_abs]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => (1 - G x) p.1 p.2) fun p => gradient w x p.1 p.2
  have hh := Real.abs_le_sqrt hs
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),hn,hn,norm_sub_rev] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))

variable (hU : IsOpen U) (hw : ∀ b, ContDiffOn ℝ 2 (fun x => w x b) U) (hc : CompactIn U w)

include hU hw hc in
/-- The first derivatives of a compactly supported field are square integrable, and so are the
divergence and the curl. For a continuous matrix so is the perturbed divergence. -/
theorem square_integrable (hG : ContinuousOn G U) : MemLp (gradient w) 2 (volume.restrict U) ∧
    MemLp (divergence w) 2 (volume.restrict U) ∧ MemLp (curl w) 2 (volume.restrict U) ∧
    MemLp (perturbed G w) 2 (volume.restrict U) := by
  obtain ⟨K,hK,hKU,h₀⟩ := hc
  have hp := partials_continuous hU hw
  have hz {x : X} (hx : x ∈ U) (hn : x ∉ K) := partials_zero hU hK h₀ hx hn
  have hm {V : Type} [NormedAddCommGroup V] {f : X → V} [SecondCountableTopology V]
      (hf : ContinuousOn f U) (hf₀ : ∀ x ∈ U, x ∉ K → f x = 0) : MemLp f 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable hU.measurableSet)).mpr
      (integrable_of_compact hU hK hKU (hf.norm.pow 2) fun x hx hn => by simp [hf₀ x hx hn])
  have hgrad : ContinuousOn (gradient w) U :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => hp a b
  have hcurl : ContinuousOn (curl w) U :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => (hp a b).sub (hp b a)
  have hdiv : ContinuousOn (divergence w) U := continuousOn_finsetSum _ fun a _ => hp a a
  have hG' (a b : Fin 3) : ContinuousOn (fun x => G x a b) U :=
    continuousOn_pi.mp (continuousOn_pi.mp hG a) b
  have hper : ContinuousOn (perturbed G w) U := continuousOn_finsetSum _ fun a _ =>
    continuousOn_finsetSum _ fun b _ => (hG' a b).mul (hp a b)
  refine ⟨hm hgrad ?_,hm hdiv ?_,hm hcurl ?_,hm hper ?_⟩
  · intro x hx hn
    ext a b
    exact hz hx hn a b
  · intro x hx hn
    exact Finset.sum_eq_zero fun a _ => hz hx hn a a
  · intro x hx hn
    ext a b
    exact (congrArg₂ (· - ·) (hz hx hn a b) (hz hx hn b a)).trans (sub_zero 0)
  · intro x hx hn
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hz hx hn,mul_zero]

include hU hw hc in
/-- The identity `‖∂w‖² = ‖div w‖² + ½‖H‖²`. -/
theorem energy_identity : ∫ x in U, ‖gradient w x‖ ^ 2 =
    (∫ x in U, ‖divergence w x‖ ^ 2) + 1/2 * ∫ x in U, ‖curl w x‖ ^ 2 := by
  have hs := square_integrable (G := fun _ => 1) hU hw hc continuousOn_const
  have hi (a b c d : Fin 3) : IntegrableOn (fun x => partials w a b x * partials w c d x) U := by
    obtain ⟨K,hK,hKU,h₀⟩ := hc
    exact integrable_of_compact hU hK hKU
      ((partials_continuous hU hw a b).mul (partials_continuous hU hw c d))
      fun x hx hn => by rw [partials_zero hU hK h₀ hx hn,zero_mul]
  have hj : IntegrableOn (fun x => ∑ a, ∑ b, partials w a b x * partials w b a x) U :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b b a
  have he : ∫ x in U, ∑ a, ∑ b, partials w a b x * partials w b a x =
      ∫ x in U, ‖divergence w x‖ ^ 2 := by
    simp_rw [divergence_square]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b b a,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi b b a a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hi a b b a,integral_finsetSum _ fun b _ => hi b b a a]
    exact Finset.sum_congr rfl fun b _ => integral_swap hU hw hc a b
  simp_rw [curl_square]
  have hq : IntegrableOn (fun x => ‖gradient w x‖ ^ 2) U :=
    (memLp_two_iff_integrable_sq_norm hs.1.1).mp hs.1
  rw [integral_sub (hq.const_mul 2) (hj.const_mul 2),integral_const_mul,integral_const_mul,he]
  ring

include hU hw hc in
/-- **Lemma** `st:fd190-1:perturbation`, on an arbitrary open set. All sizes are finite. The
matrices have the Euclidean norm of their entries. -/
theorem perturbation (hG : ContinuousOn G U) (hb : ∀ x ∈ U, ‖G x - 1‖ ≤ 1/2) :
    eLpNorm (gradient w) 2 (volume.restrict U) ≤
      2 * (eLpNorm (perturbed G w) 2 (volume.restrict U) +
        eLpNorm (curl w) 2 (volume.restrict U)) := by
  obtain ⟨hg,hd,hh,hp⟩ := square_integrable hU hw hc hG
  have hid := energy_identity hU hw hc
  rw [← square_size hg,← square_size hd,← square_size hh] at hid
  have ht : eLpNorm (divergence w) 2 (volume.restrict U) ≤
      eLpNorm (perturbed G w) 2 (volume.restrict U) +
        ENNReal.ofReal (1/2) * eLpNorm (gradient w) 2 (volume.restrict U) := by
    have hs := eLpNorm_add_le hp.1 (hd.sub hp).1 (p := 2) (by norm_num)
    rw [add_sub_cancel] at hs
    refine hs.trans (add_le_add_right ?_ _)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
    exact ae_restrict_of_forall_mem hU.measurableSet fun x hx => defect_le (hb x hx)
  set A := eLpNorm (gradient w) 2 (volume.restrict U)
  set P := eLpNorm (perturbed G w) 2 (volume.restrict U)
  set C := eLpNorm (curl w) 2 (volume.restrict U)
  set Q := eLpNorm (divergence w) 2 (volume.restrict U)
  have hA : A ≠ ⊤ := hg.2.ne
  have hP : P ≠ ⊤ := hp.2.ne
  have hC : C ≠ ⊤ := hh.2.ne
  have hQ : Q ≠ ⊤ := hd.2.ne
  have hr : Q.toReal ≤ P.toReal + 1/2 * A.toReal := by
    have hm := ENNReal.toReal_mono (by finiteness) ht
    rwa [ENNReal.toReal_add hP (by finiteness),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)] at hm
  have hle : A.toReal ≤ Q.toReal + C.toReal := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := Q)) (ENNReal.toReal_nonneg (a := C)),
      sq_nonneg C.toReal]
  rw [← ENNReal.toReal_le_toReal hA (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_add hP hC,ENNReal.toReal_ofNat]
  linarith

/-- **Lemma** `st:fd190-1:perturbation` as stated, on the ball `B_t`. -/
theorem ball_perturbation {t : ℝ} {w : X → Fin 3 → ℝ} {G : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hG : ContDiffOn ℝ ∞ G (Metric.ball 0 t)) (hb : ∀ x ∈ Metric.ball (0:X) t, ‖G x - 1‖ ≤ 1/2)
    (hw : ContDiffOn ℝ ∞ w (Metric.ball 0 t)) (hc : CompactIn (Metric.ball 0 t) w) :
    eLpNorm (gradient w) 2 (volume.restrict (Metric.ball 0 t)) ≤
      2 * (eLpNorm (perturbed G w) 2 (volume.restrict (Metric.ball 0 t)) +
        eLpNorm (curl w) 2 (volume.restrict (Metric.ball 0 t))) :=
  perturbation Metric.isOpen_ball
    (fun b => (contDiffOn_pi.mp hw b).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hc
    hG.continuousOn hb

end Curvature.Terminal.PerturbedDivergence
