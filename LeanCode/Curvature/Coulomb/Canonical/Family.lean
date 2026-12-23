import Curvature.Coulomb.Window.Coefficients

/-!
# Linear functions of the first derivatives

For `st:coulomb:canonical-lemma`. The derivatives of the canonical columns and their connection have
the form `L(g)[Dg]` with a smooth family `L` of linear maps on an open set of matrices. On a compact
set of matrices `L` and its derivative are bounded, so `L(g)[Dg]` is at most `C |Dg|` and its
derivative is at most `C (|D²g| + |Dg|²)`. The bounded calculus gives the memberships.
-/

open Filter MeasureTheory Module Set Metric
open scoped ENNReal ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Canonical

open Harmonic (X)
open Sobolev (axis classicalGradient Gradient)
open Window (BoundedPath SobolevPath)

section Gradients

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V}

theorem component_le (f : X → V) (x : X) (i : Fin 3) :
    ‖fderiv ℝ f x (axis i)‖ ≤ ‖classicalGradient f x‖ :=
  PiLp.norm_apply_le (classicalGradient f x) i

/-- A bound for all partial derivatives bounds the gradient. -/
theorem gradient_le {x : X} {c : ℝ} (h : ∀ i, ‖fderiv ℝ f x (axis i)‖ ≤ c) :
    ‖classicalGradient f x‖ ≤ 3 * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0)
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg c]

theorem gradient_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (classicalGradient f) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => V).symm.contDiff.comp
    (contDiff_pi.mpr fun _ => (hf.fderiv_right (by simp)).clm_apply contDiff_const)

end Gradients

section Pairs

variable {M D W : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {U K : Set M} {L : M → D → W}

/-- A family of linear maps that is smooth on an open set of parameters. -/
structure LinearFamily (U : Set M) (L : M → D → W) : Prop where
  linear : ∀ G, IsLinearMap ℝ (L G)
  smooth : ∀ v, ContDiffOn ℝ ∞ (fun G => L G v) U

/-- The family with values in the space of linear maps. -/
theorem LinearFamily.exists_map (hL : LinearFamily U L) : ∃ T : M → D →L[ℝ] W,
    ContDiffOn ℝ ∞ T U ∧ ∀ G v, T G v = L G v := by
  refine ⟨fun G => LinearMap.toContinuousLinearMap ((hL.linear G).mk' (L G)), ?_, fun _ _ => rfl⟩
  exact contDiffOn_clm_apply.mpr hL.smooth

theorem LinearFamily.comp_smooth (hL : LinearFamily U L) {G : X → M} {H : X → D}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (hb : ∀ x, G x ∈ U) :
    ContDiff ℝ ∞ fun x => L (G x) (H x) := by
  obtain ⟨T, hT, he⟩ := hL.exists_map
  rw [show (fun x => L (G x) (H x)) = fun x => T (G x) (H x) from funext fun x => (he _ _).symm]
  exact (hT.comp_contDiff hG hb).clm_apply hH

/-- The value and the derivatives of `L(G)[H]`, with one constant for all fields. -/
theorem LinearFamily.bounds (hL : LinearFamily U L) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : X → M) (H : X → D), ContDiff ℝ ∞ G → ContDiff ℝ ∞ H →
      (∀ x, G x ∈ K) → ∀ x, ‖L (G x) (H x)‖ ≤ C * ‖H x‖ ∧
        ∀ u, ‖fderiv ℝ (fun y => L (G y) (H y)) x u‖ ≤
          C * (‖fderiv ℝ G x u‖ * ‖H x‖ + ‖fderiv ℝ H x u‖) := by
  obtain ⟨T, hT, he⟩ := hL.exists_map
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn (hT.continuousOn.mono hKU)
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn
    (((hT.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn).mono hKU)
  let C : ℝ := max (max a b) 0
  refine ⟨C, le_max_right _ _, fun G H hG hH hm x => ?_⟩
  have h₀ : 0 ≤ C := le_max_right _ _
  have ha' : ‖T (G x)‖ ≤ C := (ha _ (hm x)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hb' : ‖fderiv ℝ T (G x)‖ ≤ C :=
    (hb _ (hm x)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h₁ : HasFDerivAt T (fderiv ℝ T (G x)) (G x) :=
    ((hT.contDiffAt (hU.mem_nhds (hKU (hm x)))).differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt G (fderiv ℝ G x) x := (hG.differentiable (by simp) x).hasFDerivAt
  have h₃ : HasFDerivAt H (fderiv ℝ H x) x := (hH.differentiable (by simp) x).hasFDerivAt
  have hd := ((h₁.comp x h₂).clm_apply h₃).fderiv
  have hv : (fun y => L (G y) (H y)) = fun y => (T ∘ G) y (H y) :=
    funext fun y => (he _ _).symm
  refine ⟨?_, fun u => ?_⟩
  · rw [← he]
    exact (T (G x)).le_of_opNorm_le ha' _
  · rw [hv, hd]
    have h₄ := (T (G x)).le_of_opNorm_le ha' (fderiv ℝ H x u)
    have h₅ := ContinuousLinearMap.le_of_opNorm_le _
      ((fderiv ℝ T (G x)).le_of_opNorm_le hb' (fderiv ℝ G x u)) (H x)
    refine (norm_add_le _ _).trans ((add_le_add h₄ h₅).trans_eq ?_)
    ring

/-- A path of parameters with bounded values and a path in every `Hʳ`. -/
theorem LinearFamily.path [FiniteDimensional ℝ M] [FiniteDimensional ℝ W] (hL : LinearFamily U L)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {a b : ℝ} {k : ℕ∞} {r : ℕ} {G : ℝ → X → M}
    {H : ℝ → X → D} (hm : ∀ t ∈ Icc a b, ∀ x, G t x ∈ K) (hG : BoundedPath a b k r G)
    (hH : SobolevPath a b k r H) : SobolevPath a b k r fun t x => L (G t x) (H t x) := by
  obtain ⟨T, hT, he⟩ := hL.exists_map
  have h₁ : BoundedPath a b k r fun t x => T (G t x) := hG.comp_compact hK hU hKU hT hm
  have h₂ := SobolevPath.apply₂ (ContinuousLinearMap.id ℝ (D →L[ℝ] W)) h₁ hH
  refine h₂.congr fun t _ => funext fun x => ?_
  exact (he (G t x) (H t x)).symm

end Pairs

section Values

variable {M W : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U K : Set M} {L : M → Gradient 3 M → W}

/-- The value of a family of linear maps at the first derivatives of a field. -/
def value (L : M → Gradient 3 M → W) (G : X → M) (x : X) : W := L (G x) (classicalGradient G x)

/-- The pointwise bounds of `L(g)[Dg]` and of its derivatives, with one constant for all fields. -/
theorem value_bounds (hL : LinearFamily U L) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : X → M, ContDiff ℝ ∞ G → (∀ x, G x ∈ K) → ∀ x,
      ‖value L G x‖ ≤ C * ‖classicalGradient G x‖ ∧
      ‖classicalGradient (value L G) x‖ ≤
        C * (‖classicalGradient (classicalGradient G) x‖ + ‖classicalGradient G x‖ ^ 2) := by
  obtain ⟨C, h₀, hC⟩ := hL.bounds hU hK hKU
  refine ⟨3 * C, by positivity, fun G hG hm x => ?_⟩
  obtain ⟨h₁, h₂⟩ := hC G (classicalGradient G) hG (gradient_smooth hG) hm x
  have hn := norm_nonneg (classicalGradient G x)
  refine ⟨h₁.trans (by nlinarith), (gradient_le (c := C *
    (‖classicalGradient (classicalGradient G) x‖ + ‖classicalGradient G x‖ ^ 2))
      fun i => (h₂ (axis i)).trans (mul_le_mul_of_nonneg_left ?_ h₀)).trans_eq (by ring)⟩
  have h₃ := mul_le_mul_of_nonneg_right (component_le G x i) hn
  have h₄ := component_le (classicalGradient G) x i
  rw [sq]
  linarith

end Values

end Curvature.Coulomb.Canonical
