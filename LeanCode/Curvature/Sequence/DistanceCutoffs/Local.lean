import Curvature.Sequence.DistanceCutoffs.Charts
import Curvature.Sequence.DistanceCutoffs.Envelope
import Curvature.Geometry.Bracket

/-!
# Local smoothing of a metric Lipschitz function

On a normalized patch the straight-line estimate and the derivative
estimate each cost a factor √2. Hence the derivative of the local
approximant is bounded by twice the original Lipschitz constant.

See `st:sequence:distance-cutoffs`.
-/

open Filter Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.DistanceCutoffs

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,E)

open MeasureTheory

namespace Patch

variable (C : Patch g)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem differential_bound {p : M} (hp : p ∈ C.χ.source) (v : TangentSpace I₀ p) :
    ‖differential C.atlas hp v‖ ≤ Real.sqrt 2 * Real.sqrt (g p v v) := by
  have h := C.lower _ (C.χ.map_source hp) (differential C.atlas hp v)
  rw [coefficients_apply C.atlas hp,ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.le_sqrt_of_sq_le h

variable (hg : IsRiemannian 𝓘(ℝ,E) g)

include hg

theorem segment (x y : E) (hx : x ∈ C.χ.target) (hy : y ∈ C.χ.target) :
    hg.edist (C.χ.symm x) (C.χ.symm y) ≤ ENNReal.ofReal (Real.sqrt 2 * ‖x-y‖) := by
  let L : ℝ → E := fun t => x + t • (y-x)
  let γ := C.χ.symm ∘ L
  have hseg (t) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ C.χ.target :=
    C.convex.add_smul_sub_mem hx hy ht
  have hc : ContDiff ℝ 1 L := by unfold L; fun_prop
  have hγ : ContMDiffOn 𝓘(ℝ) I₀ 1 γ (Icc 0 1) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas C.atlas).of_le (by simp)).comp
      hc.contMDiff.contMDiffOn hseg
  have hs (t) (ht : t ∈ Icc (0:ℝ) 1) : hg.speed γ t ≤ Real.sqrt 2 * ‖x-y‖ := by
    have hl : HasDerivAt L (y-x) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    have hh := (contMDiffAt_symm_of_mem_maximalAtlas C.atlas (hseg t ht)).mdifferentiableAt
      (by simp)
    have hd : mfderiv 𝓘(ℝ) I₀ γ t 1 = mfderiv I₀ I₀ C.χ.symm (L t) (y-x) := by
      unfold γ
      erw [mfderiv_comp (f := L) t hh hl.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,
        ContinuousLinearMap.comp_apply,hl.hasFDerivAt.fderiv]
      exact congrArg (mfderiv I₀ I₀ C.χ.symm (L t))
        (show (ContinuousLinearMap.toSpanSingleton ℝ (y-x)) 1 = y-x by simp)
    rw [hg.speed_eq,hd,norm_sub_rev]
    have h := Real.sqrt_le_sqrt (C.upper (L t) (hseg t ht) (y-x))
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have he := hg.edist_le_elength zero_le_one hγ
  rw [show γ 0 = C.χ.symm x by simp [γ,L],show γ 1 = C.χ.symm y by simp [γ,L],
    hg.elength_of_integrable (hg.integrableOn_speed zero_le_one hγ)] at he
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (setIntegral_mono_on (hg.integrableOn_speed zero_le_one hγ)
    (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc hs).trans_eq ?_
  simp [Real.volume_real_Icc]

theorem local_envelope {K : Set M} {L δ : ℝ} {w : M → ℝ}
    (hk : IsCompact K) (hK : K ⊆ C.χ.source)
    (hL : 0 < L) (hb : ∀ p, w p ∈ Icc (0:ℝ) 1)
    (hl : ∀ x y, hg.edist x y ≠ ⊤ → |w x - w y| ≤ L * (hg.edist x y).toReal)
    (hδ : 0 < δ) :
    ∃ a : M → ℝ, ContMDiffOn I₀ 𝓘(ℝ,ℝ) ∞ a C.χ.source ∧
      (∀ p ∈ K, w p ≤ a p ∧ a p ≤ 1 ∧ a p ≤ w p + 2*δ) ∧
      ∀ p ∈ K, ∀ v, |mvfderiv I₀ a p v| ≤ 2*L * Real.sqrt (g p v v) := by
  have hkc := hk.image_of_continuousOn (C.χ.continuousOn.mono hK)
  have hc : C.χ '' K ⊆ C.χ.target := image_subset_iff.mpr fun _ hp => C.χ.map_source (hK hp)
  have hh (x) (hx : x ∈ C.χ.target) (y) (hy : y ∈ C.χ.target) :
      |(w ∘ C.χ.symm) x - (w ∘ C.χ.symm) y| ≤ (L * Real.sqrt 2) * ‖x-y‖ := by
    have hs := C.segment hg x y hx hy
    refine (hl _ _ (hs.trans_lt ENNReal.ofReal_lt_top).ne).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq
      (ENNReal.toReal_ofReal (by positivity))) hL.le
  obtain ⟨f,hf,hd,h₁,h₂⟩ := envelope hkc hc (fun _ _ => hb _) (by positivity) hh hδ
  refine ⟨f ∘ C.χ,hf.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas C.atlas),?_,?_⟩
  · intro p hp
    have hv := h₁ _ (C.χ.map_source (hK hp))
    have hu := h₂ _ (mem_image_of_mem C.χ hp)
    rw [C.χ.left_inv (hK hp)] at hv hu
    exact ⟨hv.1,hv.2,hu⟩
  · intro p hp v
    have hm := mfderiv_comp p ((hf.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas C.atlas (hK hp)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hm
    have he : mvfderiv I₀ (f ∘ C.χ) p v =
        fderiv ℝ f (C.χ p) (differential C.atlas (hK hp) v) := DFunLike.congr_fun hm v
    rw [he]
    refine (hd _ _).trans ((mul_le_mul_of_nonneg_left (C.differential_bound (hK hp) v)
      (by positivity : 0 ≤ L * Real.sqrt 2)).trans_eq ?_)
    rw [show L * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (g p v v)) =
      (Real.sqrt 2)^2 * L * Real.sqrt (g p v v) by ring,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end Patch

end Curvature.Sequence.DistanceCutoffs
