import Curvature.LeafHessian.Frame

/-!
# The divergence form of the equations for frame derivatives

For `st:a25-leaf-inverse:hessians`. Smooth functions `v_1, v_2, v_3` with curls
`P_{mj} = e_m v_j - e_j v_m` and divergence `L = ∑ e_i v_i + c_i v_i` satisfy
`Δ_g v_j = div_g (∑ F_{jm} e_m)` weakly, where
`F_{jm} = P_{mj} + δ_{jm} L - c_j v_m + ∑ v_i (A_{ij}^m - A_{ji}^m)`. No derivative of the rotation
array enters. For `v = χ du` the curls and the divergence contain only `χ Δ_g u` and products of
first derivatives.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LeafHessian
open Green (covectorLength pair)
open Harmonic (X laplacian volumeMeasure)
open LeafInverse (Frame LeafEquation frameDivergence traceTerm)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (F : Frame g) (hg : IsRiemannian I g) {u χ : M → ℝ}

/-- The divergence `∑ e_i v_i + c_i v_i` of the field `∑ v_i e_i`. -/
def frameTrace (v : Fin 3 → M → ℝ) (x : M) : ℝ :=
  ∑ i, (along F i (v i) x + F.trace hg i x * v i x)

/-- The fluxes `F_{jm}` of the equations for the functions `v_j`. -/
def fluxField (v : Fin 3 → M → ℝ) (j : Fin 3) (x : M) : X := WithLp.toLp 2 fun m =>
  along F m (v j) x - along F j (v m) x + (if m = j then frameTrace F hg v x else 0) -
    F.trace hg j x * v m x + ∑ i, v i x * bracketEntry F hg i j m x

theorem fluxField_continuous {v : Fin 3 → M → ℝ} (hv : ∀ i, ContMDiff I ℝ₀ ∞ (v i)) (j : Fin 3) :
    Continuous (fluxField F hg v j) := by
  have h₁ (i k : Fin 3) := (along_smooth F hg (hv k) i).continuous
  have h₂ (i : Fin 3) := F.trace_continuous hg i
  have h₃ (i : Fin 3) := (hv i).continuous
  have h₄ (i m k : Fin 3) := rotation_continuous F hg i m k
  have h₅ : Continuous (frameTrace F hg v) :=
    continuous_finsetSum _ fun i _ => (h₁ i i).add ((h₂ i).mul (h₃ i))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun m => ?_)
  refine ((((h₁ m j).sub (h₁ j m)).add ?_).sub ((h₂ j).mul (h₃ m))).add
    (continuous_finsetSum _ fun i _ => (h₃ i).mul ((h₄ i m j).sub (h₄ j m i)))
  split_ifs
  exacts [h₅,continuous_const]

omit [IsManifold I ∞ M] in
theorem along_zero {v : M → ℝ} {x : M} (h : v =ᶠ[𝓝 x] 0) (i : Fin 3) : along F i v x = 0 := by
  rw [along_congr F h i]
  have : mvfderiv I (0 : M → ℝ) x = 0 := mvfderiv_const («I» := I) (0 : ℝ)
  rw [along,this]
  rfl

theorem fluxField_support {v : Fin 3 → M → ℝ} {k : M → ℝ} (hk : HasCompactSupport k)
    (hv : ∀ i x, k x = 0 → v i x = 0) (j : Fin 3) : HasCompactSupport (fluxField F hg v j) := by
  refine hk.mono' (Function.support_subset_iff'.mpr fun x hx => ?_)
  have hz (i : Fin 3) : v i =ᶠ[𝓝 x] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy => hv i y hy
  have h₀ (i : Fin 3) : v i x = 0 := (hz i).self_of_nhds
  ext m
  simp [fluxField,frameTrace,along_zero F (hz _),h₀]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- The weak equation for each function `v_j`. -/
theorem flux_equation {v : Fin 3 → M → ℝ} (hv : ∀ i, ContMDiff I ℝ₀ ∞ (v i)) (j : Fin 3) :
    LeafEquation F hg 0 (mvfderiv I (v j)) 0 (fluxField F hg v j) := by
  intro φ hφ
  obtain ⟨hs,hk⟩ := (Green.test_univ φ).mp hφ
  let V : M → X := fun x => WithLp.toLp 2 fun i => v i x
  let W : M → X := fun x => WithLp.toLp 2 fun i => along F i (v j) x
  have hV (i : Fin 3) : ContMDiff I ℝ₀ ∞ fun x => V x i := hv i
  have hW (i : Fin 3) : ContMDiff I ℝ₀ ∞ fun x => W x i := along_smooth F hg (hv j) i
  have hφ' (i : Fin 3) := along_smooth F hg hs i
  let θ : M → ℝ := fun x => ∑ i, v i x * along F i φ x
  have hθ : ContMDiff I ℝ₀ ∞ θ := contMDiff_finsetSum fun i _ => (hv i).mul (hφ' i)
  have hθk : HasCompactSupport θ := by
    refine hk.mono' (Function.support_subset_iff'.mpr fun x hx => ?_)
    exact Finset.sum_eq_zero fun i _ => by
      rw [along_zero F (notMem_tsupport_iff_eventuallyEq.mp hx),mul_zero]
  -- the integral of a derivative along the frame
  obtain ⟨a₁,a₂,a₃⟩ := compact_green hg (F.regular j) hθ hθk
  -- integration by parts with the test function `e_j φ`
  have ht : Green.Test univ ∞ (along F j φ) :=
    (Green.test_univ _).mpr ⟨hφ' j,along_support F hk j⟩
  obtain ⟨b₁,b₂⟩ := LeafInverse.frame_parts F hg hV ht
  have b₃ : Integrable (fun x => along F j φ x * frameTrace F hg v x) (volumeMeasure hg) := by
    letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
      (hg.toSmoothMetric.volumeMeasure_properties _).1
    have hc : Continuous (frameTrace F hg v) := continuous_finsetSum _ fun i _ =>
      (along_smooth F hg (hv i) i).continuous.add
        ((F.trace_continuous hg i).mul (hv i).continuous)
    exact ((hφ' j).continuous.mul hc).integrable_of_hasCompactSupport
      (along_support F hk j).mul_right
  have c₁ := (LeafInverse.frame_parts F hg hW hφ).1
  have b₄ : ∫ x, ∑ i, V x i * mvfderiv I (along F j φ) x (F.e x i) ∂volumeMeasure hg =
      -∫ x, along F j φ x * frameTrace F hg v x ∂volumeMeasure hg := by
    rw [b₂]
    congr 2
    funext x
    rw [frameDivergence,traceTerm,← Finset.sum_add_distrib]
    rfl
  have hp : pair g (mvfderiv I (v j)) (mvfderiv I φ) =
      fun x => ∑ i, W x i * mvfderiv I φ x (F.e x i) :=
    funext fun x => pair_component F hg _ _ x
  -- the pointwise identity
  have key (x : M) : ∑ m, fluxField F hg v j x m * mvfderiv I φ x (F.e x m) =
      ∑ i, W x i * mvfderiv I φ x (F.e x i) -
        (θ x * hg.divergence (fun x => F.e x j) x + mvfderiv I θ x (F.e x j)) +
          (along F j φ x * frameTrace F hg v x +
            ∑ i, V x i * mvfderiv I (along F j φ) x (F.e x i)) := by
    have d₁ : mvfderiv I θ x (F.e x j) =
        ∑ i, (v i x * along F j (along F i φ) x + along F i φ x * along F j (v i) x) := by
      have h (i : Fin 3) := along_mul F ((hv i).mdifferentiable (by simp) x)
        ((hφ' i).mdifferentiable (by simp) x) j
      exact (along_sum F Finset.univ (fun i _ =>
        ((hv i).mul (hφ' i)).mdifferentiable (by simp) x) j).trans
          (Finset.sum_congr rfl fun i _ => h i)
    have d₂ (i : Fin 3) := commutator F hg hs i j x
    have d₃ : ∑ m, (if m = j then frameTrace F hg v x else 0) * along F m φ x =
        along F j φ x * frameTrace F hg v x := by
      simp [mul_comm]
    have d₄ : ∑ m, (∑ i, v i x * bracketEntry F hg i j m x) * along F m φ x =
        ∑ i, v i x * (along F i (along F j φ) x - along F j (along F i φ) x) := by
      simp only [d₂,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    have d₅ : θ x * hg.divergence (fun x => F.e x j) x =
        ∑ m, F.trace hg j x * v m x * along F m φ x := by
      rw [show hg.divergence (fun x => F.e x j) x = F.trace hg j x from rfl,mul_comm,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
    rw [d₁,d₅,← d₃]
    have d₆ : ∑ m, fluxField F hg v j x m * mvfderiv I φ x (F.e x m) =
        ∑ m, (along F m (v j) x * along F m φ x - along F j (v m) x * along F m φ x +
          (if m = j then frameTrace F hg v x else 0) * along F m φ x -
          F.trace hg j x * v m x * along F m φ x) +
        ∑ m, (∑ i, v i x * bracketEntry F hg i j m x) * along F m φ x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      change (_ - _ + _ - _ + _) * along F m φ x = _
      ring
    rw [d₆,d₄]
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    change _ = along F m (v j) x * along F m φ x - _ + (_ + v m x * along F m (along F j φ) x)
    ring
  simp only [Pi.zero_apply,zero_mul,sub_zero,integral_zero,neg_zero,zero_add]
  rw [hp]
  simp only [key]
  have c₂ : Integrable (fun x => θ x * hg.divergence (fun x => F.e x j) x +
      mvfderiv I θ x (F.e x j)) (volumeMeasure hg) := a₁.add a₂
  have c₃ : Integrable (fun x => along F j φ x * frameTrace F hg v x +
      ∑ i, V x i * mvfderiv I (along F j φ) x (F.e x i)) (volumeMeasure hg) := b₃.add b₁
  have c₄ : Integrable (fun x => ∑ i, W x i * mvfderiv I φ x (F.e x i) -
      (θ x * hg.divergence (fun x => F.e x j) x + mvfderiv I θ x (F.e x j)))
      (volumeMeasure hg) := c₁.sub c₂
  rw [integral_add c₄ c₃,integral_sub c₁ c₂,integral_add a₁ a₂,integral_add b₃ b₁,a₃,b₄]
  ring

section Cut

variable (hu : ContMDiff I ℝ₀ ∞ u) (hχ : ContMDiff I ℝ₀ ∞ χ)

/-- The cut derivatives `χ e_j u`. -/
def cutDerivative (χ u : M → ℝ) (j : Fin 3) (x : M) : ℝ := χ x * along F j u x

include hu hχ

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
include hg in
theorem cutDerivative_smooth (j : Fin 3) : ContMDiff I ℝ₀ ∞ (cutDerivative F χ u j) :=
  hχ.mul (along_smooth F hg hu j)

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
include hg in
theorem cutDerivative_along (i j : Fin 3) (x : M) : along F i (cutDerivative F χ u j) x =
    χ x * along F i (along F j u) x + along F j u x * along F i χ x :=
  along_mul F (hχ.mdifferentiable (by simp) x)
    ((along_smooth F hg hu j).mdifferentiable (by simp) x) i

/-- The divergence of the cut gradient. -/
theorem cut_trace (x : M) : frameTrace F hg (cutDerivative F χ u) x =
    χ x * laplacian hg u x + ∑ i, along F i u x * along F i χ x := by
  rw [laplacian_frame F hg hu,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cutDerivative_along F hg hu hχ,cutDerivative]
  ring

/-- The size of the sources in the equations for the cut derivatives. -/
def cutSource (χ u : M → ℝ) (x : M) : ℝ :=
  |χ x * laplacian hg u x| +
    covectorLength g (mvfderiv I χ) x * covectorLength g (mvfderiv I u) x +
      F.rotationSize hg x * (|χ x| * covectorLength g (mvfderiv I u) x)

theorem cut_flux_le (j : Fin 3) (x : M) :
    ‖fluxField F hg (cutDerivative F χ u) j x‖ ≤ 45 * cutSource F hg χ u x := by
  set a := F.rotationSize hg x with ha
  set b := covectorLength g (mvfderiv I u) x with hb
  set d := covectorLength g (mvfderiv I χ) x with hd
  have ha₀ : 0 ≤ a := F.rotationSize_nonneg hg x
  have hb₀ : 0 ≤ b := Frame.length_nonneg _ _
  have hd₀ : 0 ≤ d := Frame.length_nonneg _ _
  have hw (i : Fin 3) : |along F i u x| ≤ b := along_le F hg u i x
  have hd (i : Fin 3) : |along F i χ x| ≤ d := along_le F hg χ i x
  have hv (i : Fin 3) : |cutDerivative F χ u i x| ≤ |χ x| * b := by
    rw [cutDerivative,abs_mul]
    exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
  have hv₀ : 0 ≤ |χ x| * b := by positivity
  have p₁ (i m : Fin 3) : |along F i u x * along F m χ x| ≤ d * b := by
    rw [abs_mul,mul_comm d]
    exact mul_le_mul (hw i) (hd m) (abs_nonneg _) hb₀
  have p₂ (i m l : Fin 3) : |bracketEntry F hg i m l x * (χ x * along F l u x)| ≤
      2 * (a * (|χ x| * b)) := by
    rw [abs_mul]
    exact (mul_le_mul (bracketEntry_le F hg i m l x) (hv l) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have p₃ (i m : Fin 3) : |F.trace hg i x * cutDerivative F χ u m x| ≤ 3 * (a * (|χ x| * b)) := by
    rw [abs_mul]
    exact (mul_le_mul (trace_abs F hg i x) (hv m) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have q₁ (m : Fin 3) : along F m (cutDerivative F χ u j) x - along F j (cutDerivative F χ u m) x =
      ∑ l, bracketEntry F hg m j l x * (χ x * along F l u x) +
        (along F j u x * along F m χ x - along F m u x * along F j χ x) := by
    rw [cutDerivative_along F hg hu hχ,cutDerivative_along F hg hu hχ]
    have h := commutator F hg hu m j x
    have h' : ∑ l, bracketEntry F hg m j l x * (χ x * along F l u x) =
        χ x * ∑ l, bracketEntry F hg m j l x * along F l u x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h',← h]
    ring
  have s (f : Fin 3 → ℝ) (c : ℝ) (h : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ 3 * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans
      (le_of_eq ?_))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have e₁ (m : Fin 3) := s _ _ (p₂ m j)
  have e₂ (m : Fin 3) : |along F j u x * along F m χ x - along F m u x * along F j χ x| ≤
      2 * (d * b) := (abs_sub _ _).trans (by linarith [p₁ j m,p₁ m j])
  have e₃ : |frameTrace F hg (cutDerivative F χ u) x| ≤
      |χ x * laplacian hg u x| + 3 * (d * b) := by
    rw [cut_trace F hg hu hχ]
    exact (abs_add_le _ _).trans (add_le_add_right (s _ _ fun i => p₁ i i) _)
  have e₄ (m : Fin 3) := s (fun i => cutDerivative F χ u i x * bracketEntry F hg i j m x)
    (2 * (a * (|χ x| * b))) fun i => by
      rw [abs_mul,mul_comm]
      exact (mul_le_mul (bracketEntry_le F hg i j m x) (hv i) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
  have hn₁ : 0 ≤ |χ x * laplacian hg u x| := abs_nonneg _
  have hn₂ : 0 ≤ d * b := mul_nonneg hd₀ hb₀
  have hn₃ : 0 ≤ a * (|χ x| * b) := mul_nonneg ha₀ hv₀
  have hm (m : Fin 3) : |fluxField F hg (cutDerivative F χ u) j x m| ≤
      15 * cutSource F hg χ u x := by
    change |_ - _ + _ - _ + _| ≤ 15 * (_ + d * b + a * (|χ x| * b))
    rw [q₁ m]
    have e₅ : |(if m = j then frameTrace F hg (cutDerivative F χ u) x else 0)| ≤
        |χ x * laplacian hg u x| + 3 * (d * b) := by
      split_ifs
      · exact e₃
      · rw [abs_zero]
        positivity
    refine (abs_add_le _ _).trans ((add_le_add_left ((abs_sub _ _).trans (add_le_add_left
      ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _).trans ?_)
    linarith [e₁ m,e₂ m,p₃ j m,e₄ m]
  have hl : ‖fluxField F hg (cutDerivative F χ u) j x‖ ≤
      ∑ m, |fluxField F hg (cutDerivative F χ u) j x m| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
    simp only [Fin.sum_univ_three,Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (fluxField F hg (cutDerivative F χ u) j x 0))
      (abs_nonneg (fluxField F hg (cutDerivative F χ u) j x 1)),
      mul_nonneg (abs_nonneg (fluxField F hg (cutDerivative F χ u) j x 0))
      (abs_nonneg (fluxField F hg (cutDerivative F χ u) j x 2)),
      mul_nonneg (abs_nonneg (fluxField F hg (cutDerivative F χ u) j x 1))
      (abs_nonneg (fluxField F hg (cutDerivative F χ u) j x 2))]
  refine hl.trans ((Finset.sum_le_sum fun m _ => hm m).trans (le_of_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Cut

end Curvature.LeafHessian
