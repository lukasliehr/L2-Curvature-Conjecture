import Curvature.Optical.MassiveShear.Symbols.Pull
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Orders from spatial derivatives and a closed angular recursion

For `st:fd116-1:coefficients`. The exterior hypotheses bound the Cartesian derivatives of the
components of the successive round derivatives. In a smooth frame the angular derivative of the
components of one order is a smooth combination of those of this order and the next one.
Induction on the number of derivatives then bounds all joint derivatives for large `x`. On
bounded `x` the bounds follow from compactness and smoothness up to the caps.
-/

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Space)
open JetProducts (jet)
open Sharp (X)
open Sobolev (axis)

/-- Jets in some variables are bounded on compact sets of points and parameters. -/
theorem jets_param {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set P} {O : Set E}
    (hA : UniqueDiffOn ℝ A) (hO : IsOpen O) {g : P × E → F} (hg : ContDiffOn ℝ ∞ g (A ×ˢ O))
    {C : Set (P × E)} (hC : IsCompact C) (hs : C ⊆ A ×ˢ O) (m : ℕ) :
    ∃ B : ℝ, ∀ q ∈ C, jet m (fun e => g (q.1,e)) q.2 ≤ B := by
  have h (k : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : P × E → F},
      ContDiffOn ℝ ∞ g (A ×ˢ O) →
      ∃ B : ℝ, ∀ q ∈ C, ‖iteratedFDeriv ℝ k (fun e => g (q.1,e)) q.2‖ ≤ B := by
    induction k with
    | zero =>
      intro F _ _ g hg
      obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn (hg.continuousOn.mono hs)
      exact ⟨B,fun q hq => by rw [norm_iteratedFDeriv_zero]; exact hB q hq⟩
    | succ k ih =>
      intro F _ _ g hg
      have hg' : ContDiffOn ℝ ∞ (fun q => (fderivWithin ℝ g (A ×ˢ O) q).comp (.inr ℝ P E))
          (A ×ˢ O) :=
        (hg.fderivWithin (hA.prod hO.uniqueDiffOn) (by simp)).clm_comp contDiffOn_const
      obtain ⟨B,hB⟩ := ih hg'
      refine ⟨B,fun q hq => ?_⟩
      have he : fderiv ℝ (fun e => g (q.1,e)) =ᶠ[𝓝 q.2]
          fun e => (fderivWithin ℝ g (A ×ˢ O) (q.1,e)).comp (.inr ℝ P E) := by
        filter_upwards [hO.mem_nhds (hs hq).2] with e he
        have h₁ := ((hg.differentiableOn (by simp)) (q.1,e) ⟨(hs hq).1,he⟩).hasFDerivWithinAt
        have h₂ : HasFDerivWithinAt (fun e => g (q.1,e))
            ((fderivWithin ℝ g (A ×ˢ O) (q.1,e)).comp (.inr ℝ P E)) O e :=
          HasFDerivWithinAt.comp (g := g) (f := fun e => (q.1,e)) e h₁
            (hasFDerivAt_prodMk_right q.1 e).hasFDerivWithinAt fun e he => ⟨(hs hq).1,he⟩
        exact (h₂.hasFDerivAt (hO.mem_nhds he)).fderiv
      rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ k).eq_of_nhds]
      exact hB q hq
  choose B hB using fun k => h k hg
  refine ⟨∑ k ∈ Finset.range (m+1), |B k|,fun q hq => JetProducts.jet_le fun k hk => ?_⟩
  exact ((hB k q hq).trans (le_abs_self _)).trans (Finset.single_le_sum
    (f := fun k => |B k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- The jets of one more order. -/
theorem jet_succ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} {x : E} (m : ℕ) :
    jet (m+1) u x ≤ ‖u x‖ + jet m (fderiv ℝ u) x := by
  refine JetProducts.jet_le fun k hk => ?_
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact le_add_of_nonneg_right JetProducts.nonneg
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact (JetProducts.term (Nat.le_of_succ_le_succ hk)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

/-- The jets of a pair. -/
theorem jet_prod {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {u : E → F} {v : E → G} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (m : ℕ) :
    jet m (fun y => (u y,v y)) x ≤ jet m u x + jet m v x := by
  have he : (fun y => (u y,v y)) = (fun y => ContinuousLinearMap.inl ℝ F G (u y)) +
      fun y => ContinuousLinearMap.inr ℝ F G (v y) := by
    funext y
    simp
  rw [he]
  refine (JetProducts.add ((ContinuousLinearMap.inl ℝ F G).contDiff.contDiffAt.comp x hu)
    ((ContinuousLinearMap.inr ℝ F G).contDiff.contDiffAt.comp x hv) m).trans ?_
  exact add_le_add
    ((jet_post _ hu m).trans (mul_le_of_le_one_left JetProducts.nonneg
      (ContinuousLinearMap.norm_inl_le_one ..)))
    ((jet_post _ hv m).trans (mul_le_of_le_one_left JetProducts.nonneg
      (ContinuousLinearMap.norm_inr_le_one ..)))

variable {ι : Type*} {Ω : Window} {s : ℝ}

section Compose

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G]

/-- Pairs of spatial differentials. -/
def pairL (F G : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] : ((Space →L[ℝ] F) × (Space →L[ℝ] G)) →L[ℝ] Space →L[ℝ] F × G :=
  (ContinuousLinearMap.compL ℝ Space F (F × G) (.inl ℝ F G)).comp (.fst ℝ _ _) +
    (ContinuousLinearMap.compL ℝ Space G (F × G) (.inr ℝ F G)).comp (.snd ℝ _ _)

/-- The recursion coefficients for the spatial differentials. -/
def spatialL (L : (F × G) →L[ℝ] F) :
    ((Space →L[ℝ] F) × (Space →L[ℝ] G)) →L[ℝ] Space →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ Space (F × G) F L).comp (pairL F G)

theorem spatialL_apply (L : (F × G) →L[ℝ] F) (A : (Space →L[ℝ] F) × (Space →L[ℝ] G))
    (ξ : Space) : spatialL L A ξ = L (A.1 ξ,A.2 ξ) := by
  change L ((A.1 ξ,0) + (0,A.2 ξ)) = _
  rw [Prod.mk_add_mk,add_zero,zero_add]

theorem spatialL_smooth {O : Set X} {L : X → (F × G) →L[ℝ] F}
    (h : ContDiffOn ℝ ∞ L O) : ContDiffOn ℝ ∞ (fun θ => spatialL (L θ)) O := by
  have hc : ContDiff ℝ ∞ (fun M : (F × G) →L[ℝ] F =>
      ContinuousLinearMap.compL ℝ Space (F × G) F M) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (F × G) →L[ℝ] F)
      (F := (Space →L[ℝ] F × G) →L[ℝ] Space →L[ℝ] F) _
  have h₁ : ContDiffOn ℝ ∞ (fun θ => ContinuousLinearMap.compL ℝ Space (F × G) F (L θ)) O :=
    hc.comp_contDiffOn h
  have h₂ : ContDiffOn ℝ ∞ (fun _ : X => pairL F G) O := contDiffOn_const
  exact h₁.clm_comp h₂

end Compose

/-- Arrays with a closed angular recursion and decaying spatial derivatives for large `x`. -/
structure Family (Ω : Window) (s : ℝ) (V : ℕ → Type) [∀ j, NormedAddCommGroup (V j)]
    [∀ j, NormedSpace ℝ (V j)] (c : ∀ j, ι → Space × X → V j)
    (L : ∀ j, Fin 2 → X → (V j × V (j+1)) →L[ℝ] V j) : Prop where
  smooth : ∀ j τ x, ∀ θ ∈ Ω.W, ContDiffAt ℝ ∞ (c j τ) (x,θ)
  coeff : ∀ j i, ContDiffOn ℝ ∞ (L j i) Ω.W
  step : ∀ j τ x, ∀ θ ∈ Ω.W, ∀ i, dθ (c j) τ (x,θ) (axis i) =
    L j i θ (c j τ (x,θ),c (j+1) τ (x,θ))
  decay : ∀ j n : ℕ, ∃ C ρ : ℝ, ∀ τ x, ρ ≤ ‖x‖ → ∀ θ ∈ Ω.K,
    ‖iteratedFDeriv ℝ n (fun y => c j τ (y,θ)) x‖ ≤ C * weight x ^ (-(s+n))

namespace Family

variable {V : ℕ → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {c : ∀ j, ι → Space × X → V j} {L : ∀ j, Fin 2 → X → (V j × V (j+1)) →L[ℝ] V j}
    (h : Family Ω s V c L)
include h

/-- The spatial differentials form a family of one order more. -/
theorem dx : Family Ω (s+1) (fun j => Space →L[ℝ] V j) (fun j => dx (c j))
    fun j i θ => spatialL (L j i θ) := by
  have hd (j : ℕ) (τ : ι) (x : Space) {θ : X} (hθ : θ ∈ Ω.W) :
      ContDiffAt ℝ ∞ (fderiv ℝ (c j τ)) (x,θ) := (h.smooth j τ x θ hθ).fderiv_right (by simp)
  have hx (j : ℕ) (τ : ι) (x : Space) {θ : X} (hθ : θ ∈ Ω.W) :
      HasFDerivAt (fun y => c j τ (y,θ)) (MassiveShear.dx (c j) τ (x,θ)) x :=
    HasFDerivAt.comp (g := c j τ) (f := fun y => (y,θ)) x
      ((h.smooth j τ x θ hθ).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left x θ)
  refine ⟨fun j τ x θ hθ => (hd j τ x hθ).clm_comp contDiffAt_const,
    fun j i => spatialL_smooth (h.coeff j i),fun j τ x θ hθ i => ?_,fun j n => ?_⟩
  · refine ContinuousLinearMap.ext fun ξ => ?_
    set ϑ : X := axis i with hϑ
    have h₁ : MassiveShear.dθ (MassiveShear.dx (c j)) τ (x,θ) ϑ ξ =
        fderiv ℝ (fderiv ℝ (c j τ)) (x,θ) (0,ϑ) (ξ,0) := by
      change fderiv ℝ (fun q => (fderiv ℝ (c j τ) q).comp (.inl ℝ Space X)) (x,θ) (0,ϑ) ξ = _
      rw [(((hd j τ x hθ).differentiableAt (by simp)).hasFDerivAt.clm_comp
        (hasFDerivAt_const _ _)).fderiv]
      simp
    have h₂ : fderiv ℝ (fderiv ℝ (c j τ)) (x,θ) (0,ϑ) (ξ,0) =
        fderiv ℝ (fderiv ℝ (c j τ)) (x,θ) (ξ,0) (0,ϑ) :=
      ((h.smooth j τ x θ hθ).isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq _ _
    have h₀ : HasFDerivAt (fun y => fderiv ℝ (c j τ) (y,θ))
        ((fderiv ℝ (fderiv ℝ (c j τ)) (x,θ)).comp (.inl ℝ Space X)) x :=
      HasFDerivAt.comp (g := fderiv ℝ (c j τ)) (f := fun y => (y,θ)) x
        ((hd j τ x hθ).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left x θ)
    have h₃ : HasFDerivAt (fun y => MassiveShear.dθ (c j) τ (y,θ) ϑ)
        ((ContinuousLinearMap.apply ℝ (V j) ((0,ϑ) : Space × X)).comp
          ((fderiv ℝ (fderiv ℝ (c j τ)) (x,θ)).comp (.inl ℝ Space X))) x :=
      (ContinuousLinearMap.apply ℝ (V j) ((0,ϑ) : Space × X)).hasFDerivAt.comp x h₀
    have h₄ : HasFDerivAt (fun y => MassiveShear.dθ (c j) τ (y,θ) ϑ)
        ((L j i θ).comp ((MassiveShear.dx (c j) τ (x,θ)).prod
          (MassiveShear.dx (c (j+1)) τ (x,θ)))) x := by
      rw [show (fun y => MassiveShear.dθ (c j) τ (y,θ) ϑ) = fun y => L j i θ
        (c j τ (y,θ),c (j+1) τ (y,θ)) from funext fun y => h.step j τ y θ hθ i]
      exact (L j i θ).hasFDerivAt.comp x ((hx j τ x hθ).prodMk (hx (j+1) τ x hθ))
    rw [h₁,h₂,spatialL_apply]
    exact congrArg (fun A => A ξ) (h₃.unique h₄)
  · obtain ⟨C,ρ,hC⟩ := h.decay j (n+1)
    refine ⟨C,ρ,fun τ x hr θ hθ => ?_⟩
    have he : (fun y => MassiveShear.dx (c j) τ (y,θ)) = fderiv ℝ fun y => c j τ (y,θ) :=
      funext fun y => (hx j τ y (Ω.subset hθ)).fderiv.symm
    rw [he,norm_iteratedFDeriv_fderiv]
    refine (hC τ x hr θ hθ).trans_eq ?_
    push_cast
    ring_nf

/-- All joint jets decay for large `x`. -/
theorem far (m : ℕ) (j : ℕ) : ∃ C ρ : ℝ, 0 ≤ C ∧ ∀ τ x, ρ ≤ ‖x‖ → ∀ θ ∈ Ω.K,
    jet m (c j τ ∘ zoom x) (0,θ) ≤ C * weight x ^ (-s) := by
  induction m generalizing s V j with
  | zero =>
    obtain ⟨C,ρ,hC⟩ := h.decay j 0
    refine ⟨max C 0,ρ,le_max_right _ _,fun τ x hr θ hθ => JetProducts.jet_le fun k hk => ?_⟩
    obtain rfl := Nat.le_zero.mp hk
    have h₁ := hC τ x hr θ hθ
    rw [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] at h₁
    rw [norm_iteratedFDeriv_zero,Function.comp_apply,zoom_zero]
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_rpow_pos x _).le)
  | succ m ih =>
    obtain ⟨C₀,ρ₀,h₀,hC₀⟩ := ih h j
    obtain ⟨C₁,ρ₁,h₁,hC₁⟩ := ih h (j+1)
    obtain ⟨C₂,ρ₂,h₂,hC₂⟩ := ih h.dx j
    have hL (i : Fin 2) : ContDiffOn ℝ ∞ (fun q : Space × X => L j i q.2) (univ ×ˢ Ω.W) :=
      (h.coeff j i).comp contDiffOn_snd fun q hq => hq.2
    have hB (i : Fin 2) := JetProducts.compact (isOpen_univ.prod Ω.isOpen)
      ((isCompact_singleton (x := (0 : Space))).prod Ω.compact)
      (fun q hq => mk_mem_prod (mem_univ _) (Ω.subset hq.2)) (hL i) m
    choose B hB₁ hB using hB
    let T (i : Fin 2) : V j →L[ℝ] (Space × X) →L[ℝ] V j :=
      ContinuousLinearMap.smulRightL ℝ (Space × X) (V j)
        ((EuclideanSpace.proj i : X →L[ℝ] ℝ).comp (.snd ℝ Space X))
    let R : (Space →L[ℝ] V j) →L[ℝ] (Space × X) →L[ℝ] V j :=
      (ContinuousLinearMap.compL ℝ (Space × X) Space (V j)).flip (.fst ℝ Space X)
    let I : (V j × V (j+1) →L[ℝ] V j) →L[ℝ] V j × V (j+1) →L[ℝ] V j := .id ℝ _
    let D (i : Fin 2) := ‖T i‖ * (2^m * ‖I‖ * B i * (C₀ + C₁))
    have hD (i : Fin 2) : 0 ≤ D i := by
      have := zero_le_one.trans (hB₁ i)
      positivity
    refine ⟨C₀ + (‖R‖ * C₂ + (D 0 + D 1)),max ρ₀ (max ρ₁ ρ₂),
      add_nonneg h₀ (add_nonneg (by positivity) (add_nonneg (hD 0) (hD 1))),
        fun τ x hr θ hθ => ?_⟩
    have hθ' := Ω.subset hθ
    have hw := weight_pos x
    have hp := (weight_rpow_pos x (-s)).le
    have hj₀ := hC₀ τ x ((le_max_left _ _).trans hr) θ hθ
    have hj₁ := hC₁ τ x ((le_max_left _ _).trans ((le_max_right _ _).trans hr)) θ hθ
    have hj₂ := hC₂ τ x ((le_max_right _ _).trans ((le_max_right _ _).trans hr)) θ hθ
    have hz (j : ℕ) := Order.zoomed (h.smooth j) τ x hθ'
    have hz' := Order.zoomed (h.dx.smooth j) τ x hθ'
    let v : Space × X → V j × V (j+1) := fun q =>
      ((c j τ ∘ zoom x) q,(c (j+1) τ ∘ zoom x) q)
    have hv : ContDiffAt ℝ ∞ v (0,θ) := (hz j).prodMk (hz (j+1))
    have hLθ (i : Fin 2) : ContDiffAt ℝ ∞ (fun q : Space × X => L j i q.2) (0,θ) :=
      (hL i).contDiffAt ((isOpen_univ.prod Ω.isOpen).mem_nhds ⟨mem_univ _,hθ'⟩)
    let w (i : Fin 2) : Space × X → V j := fun q => L j i q.2 (v q)
    have hw' (i : Fin 2) : ContDiffAt ℝ ∞ (w i) (0,θ) := (hLθ i).clm_apply hv
    let a₀ : Space × X → (Space × X) →L[ℝ] V j := fun q =>
      (weight x • R) ((MassiveShear.dx (c j) τ ∘ zoom x) q)
    let a (i : Fin 2) : Space × X → (Space × X) →L[ℝ] V j := fun q => T i (w i q)
    have ha₀ : ContDiffAt ℝ ∞ a₀ (0,θ) := (weight x • R).contDiff.contDiffAt.comp _ hz'
    have ha (i : Fin 2) : ContDiffAt ℝ ∞ (a i) (0,θ) := (T i).contDiff.contDiffAt.comp _ (hw' i)
    have he : fderiv ℝ (c j τ ∘ zoom x) =ᶠ[𝓝 (0,θ)] a₀ + (a 0 + a 1) := by
      have hn : ∀ᶠ q : Space × X in 𝓝 (0,θ), q.2 ∈ Ω.W :=
        continuous_snd.continuousAt.eventually_mem (Ω.isOpen.mem_nhds hθ')
      filter_upwards [hn] with q hq
      rw [zoom_fderiv ((h.smooth j τ _ q.2 hq).differentiableAt (by simp))]
      refine ContinuousLinearMap.ext fun b => ?_
      have h₄ (i : Fin 2) : L j i q.2 (v q) = MassiveShear.dθ (c j) τ (zoom x q) (axis i) :=
        (h.step j τ _ q.2 hq i).symm
      change fderiv ℝ (c j τ) (zoom x q) (weight x • b.1,b.2) =
        weight x • fderiv ℝ (c j τ) (zoom x q) (b.1,0) +
          (b.2 0 • L j 0 q.2 (v q) + b.2 1 • L j 1 q.2 (v q))
      rw [h₄,h₄,← map_smul,← map_smul,← map_smul,← map_add]
      have h₅ : b.2 0 • axis (0 : Fin 2) + b.2 1 • axis (1 : Fin 2) = b.2 :=
        (Fin.sum_univ_two (fun i => b.2 i • axis i)).symm.trans (Sobolev.sum_coord_axis b.2)
      rw [h₅]
      change _ = _ + fderiv ℝ (c j τ) (zoom x q) (0,b.2)
      rw [← map_add]
      simp
    have hv' : jet m v (0,θ) ≤ (C₀ + C₁) * weight x ^ (-s) := by
      rw [add_mul]
      exact (jet_prod (hz j) (hz (j+1)) m).trans (add_le_add hj₀ hj₁)
    have h₅ (i : Fin 2) : jet m (w i) (0,θ) ≤
        2^m * ‖I‖ * B i * (C₀ + C₁) * weight x ^ (-s) := by
      have h₆ := JetProducts.bilinear I (hLθ i) hv m
      have h₇ := hB i (0,θ) ⟨rfl,hθ⟩
      refine h₆.trans ?_
      rw [mul_assoc _ (C₀ + C₁)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₇ (by positivity)) hv' JetProducts.nonneg
        (mul_nonneg (by positivity) (zero_le_one.trans (hB₁ i)))
    have h₇ : jet m a₀ (0,θ) ≤ ‖R‖ * C₂ * weight x ^ (-s) := by
      have h₆ : ‖weight x • R‖ ≤ weight x * ‖R‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => by
          change ‖weight x • R A‖ ≤ _
          rw [norm_smul,Real.norm_of_nonneg hw.le,mul_assoc]
          exact mul_le_mul_of_nonneg_left (R.le_opNorm A) hw.le
      refine (jet_post (weight x • R) hz' m).trans ((mul_le_mul h₆ hj₂ JetProducts.nonneg
        (by positivity)).trans_eq ?_)
      have h₇ : weight x * weight x ^ (-(s+1)) = weight x ^ (-s) := by
        rw [neg_add,Real.rpow_add hw,Real.rpow_neg_one,mul_comm,mul_assoc,inv_mul_cancel₀ hw.ne',
          mul_one]
      rw [← h₇]
      ring
    have h₈ (i : Fin 2) : jet m (a i) (0,θ) ≤ D i * weight x ^ (-s) := by
      refine (jet_post (T i) (hw' i) m).trans ?_
      change _ ≤ ‖T i‖ * _ * _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₅ i) (norm_nonneg _)
    have h₉ := JetProducts.value.trans hj₀
    refine (jet_succ m).trans ?_
    rw [JetProducts.congr he m]
    have h₁₀ := JetProducts.add ha₀ ((ha 0).add (ha 1)) m
    have h₁₁ := JetProducts.add (ha 0) (ha 1) m
    have h₁₂ := h₈ 0
    have h₁₃ := h₈ 1
    calc _ ≤ C₀ * weight x ^ (-s) + (‖R‖ * C₂ * weight x ^ (-s) +
          (D 0 * weight x ^ (-s) + D 1 * weight x ^ (-s))) :=
        add_le_add h₉ (h₁₀.trans (add_le_add h₇ (h₁₁.trans (add_le_add h₁₂ h₁₃))))
      _ = _ := by ring

end Family

theorem weight_smooth : ContDiff ℝ ∞ (weight : Space → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

/-- Bounds for large `x` and smoothness on a compact set of times give the order. -/
theorem order_of_far {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set ℝ}
    (hA : IsCompact A) (hd : UniqueDiffOn ℝ A) {g : ℝ × Space × X → F}
    (hg : ContDiffOn ℝ ∞ g (A ×ˢ univ ×ˢ Ω.W))
    (hf : ∀ m : ℕ, ∃ C ρ : ℝ, 0 ≤ C ∧ ∀ (t : A) (x : Space), ρ ≤ ‖x‖ → ∀ θ ∈ Ω.K,
      jet m ((fun q => g (t,q)) ∘ zoom x) (0,θ) ≤ C * weight x ^ (-s)) :
    Order Ω s fun (t : A) q => g (t,q) := by
  have ho : IsOpen ((univ : Set Space) ×ˢ Ω.W) := isOpen_univ.prod Ω.isOpen
  refine ⟨fun t x θ hθ => ?_,fun m => ?_⟩
  · exact (hg.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨t.2,hq⟩).contDiffAt
      (ho.mem_nhds ⟨mem_univ _,hθ⟩)
  obtain ⟨C,ρ,h₀,hC⟩ := hf m
  let a : (ℝ × Space) × Space × X → ℝ × Space × X := fun q => (q.1.1,zoom q.1.2 q.2)
  have ha : ContDiff ℝ ∞ a := by
    have h₁ : ContDiff ℝ ∞ fun q : (ℝ × Space) × Space × X => q.1.2 := contDiff_fst.snd
    exact contDiff_fst.fst.prodMk ((h₁.add ((weight_smooth.comp h₁).smul contDiff_snd.fst)).prodMk
      contDiff_snd.snd)
  have hg' : ContDiffOn ℝ ∞ (g ∘ a) ((A ×ˢ univ) ×ˢ (univ ×ˢ Ω.W)) :=
    hg.comp ha.contDiffOn fun q hq => ⟨hq.1.1,mem_univ _,hq.2.2⟩
  obtain ⟨B,hB⟩ := jets_param (hd.prod uniqueDiffOn_univ) ho hg'
    (C := (A ×ˢ Metric.closedBall 0 ρ) ×ˢ (({0} : Set Space) ×ˢ Ω.K))
    ((hA.prod (isCompact_closedBall _ _)).prod (isCompact_singleton.prod Ω.compact))
    (fun q hq => ⟨⟨hq.1.1,mem_univ _⟩,mem_univ _,Ω.subset hq.2.2⟩) m
  refine ⟨max C (|B| * (1 + |ρ|) ^ |s|),fun t x θ hθ => ?_⟩
  have hp := weight_rpow_pos x (-s)
  rcases le_total ρ ‖x‖ with hx | hx
  · exact (hC t x hx θ hθ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  · have h₁ : jet m ((fun q => g (t,q)) ∘ zoom x) (0,θ) ≤ B :=
      hB ((t.1,x),(0,θ)) ⟨⟨t.2,mem_closedBall_zero_iff.mpr hx⟩,rfl,hθ⟩
    have h₂ : weight x ^ s ≤ (1 + |ρ|) ^ |s| :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_weight x) (le_abs_self s)).trans
        (Real.rpow_le_rpow (weight_pos x).le ((weight_le x).trans
          (add_le_add_right (hx.trans (le_abs_self ρ)) 1)) (abs_nonneg s))
    have h₃ : weight x ^ s * weight x ^ (-s) = 1 := by
      rw [← Real.rpow_add (weight_pos x),add_neg_cancel,Real.rpow_zero]
    calc _ ≤ |B| * 1 := (h₁.trans (le_abs_self B)).trans_eq (mul_one _).symm
      _ ≤ |B| * ((1 + |ρ|) ^ |s| * weight x ^ (-s)) := mul_le_mul_of_nonneg_left
        (h₃.symm.le.trans (mul_le_mul_of_nonneg_right h₂ hp.le)) (abs_nonneg B)
      _ = |B| * (1 + |ρ|) ^ |s| * weight x ^ (-s) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le

end Curvature.Optical.MassiveShear
