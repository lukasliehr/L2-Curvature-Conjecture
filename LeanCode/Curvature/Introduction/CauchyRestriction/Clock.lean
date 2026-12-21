import Curvature.Geometry.Causal
import Curvature.Introduction.AtlasBackground

/-!
# Strict increase of a temporal clock on causal curves

In `st:finite-P1:cauchy-restriction` the local tangent test gives a
positive derivative on the interior of each closed piece. Strict increase
follows by the mean value theorem and finite concatenation. The same
calculation verifies the inserted normal paths at both of their endpoints.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {γ : ℝ → M} {D : Time.Domain} {t : M → ℝ} {a b : ℝ} {p : M}

theorem normal_future (ht : clockSquare I g t p < 0) :
    Future I g (normal I g t) p (normalVelocity I g t p) := by
  have hn := lapse_pos ht
  have hd : g p (normal I g t p) (normalVelocity I g t p) < 0 := by
    rw [normalVelocity, map_smul, smul_eq_mul, normal_unit ht]
    simpa
  refine ⟨fun h => ?_,?_,hd⟩
  · rw [h,map_zero] at hd
    exact lt_irrefl _ hd
  rw [normalVelocity, map_smul (g p), smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul, normal_unit ht]
  exact mul_nonpos_of_nonneg_of_nonpos hn.le
    (mul_nonpos_of_nonneg_of_nonpos hn.le (by norm_num))

theorem normal_curve (ht : ∀ p, clockSquare I g t p < 0)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ D.carrier)
    (hv : ∀ u ∈ D.carrier, mfderivWithin 𝓘(ℝ, ℝ) I γ D.carrier u (1:ℝ) =
      normalVelocity I g t (γ u)) : Curve I g (normal I g t) D γ := by
  refine ⟨hc.continuousOn,fun a ha b hb hab => .single ?_⟩
  have hs := D.connected.out ha hb
  refine ⟨hab,hc.mono hs,fun u hu => ?_⟩
  have hd := (hc.mdifferentiableOn (by simp) _ (hs hu)).hasMFDerivWithinAt
  rw [(hd.mono hs).mfderivWithin ((uniqueDiffOn_Icc hab).uniqueMDiffOn u hu), hv u (hs hu)]
  exact normal_future (ht _)

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

theorem Future.clock_pos (hg : SmoothMetric I g) (ht : clockSquare I g t p < 0)
    {V : TangentSpace I p} (h : Future I g (normal I g t) p V) :
    0 < mvfderiv I t p V := by
  have he := h.directed
  rw [normal, map_smul (g p), smul_apply, smul_eq_mul, hg.gradient_pairing] at he
  exact pos_of_mul_neg_right he (neg_nonpos.mpr (lapse_pos ht).le)

theorem Piece.clock_increment (hg : SmoothMetric I g) (ht : ContMDiff I 𝓘(ℝ, ℝ) 1 t)
    (hn : ∀ p, clockSquare I g t p < 0) (h : Piece I g (normal I g t) γ a b) :
    t (γ a) < t (γ b) := by
  have hc : ContinuousOn (t ∘ γ) (Icc a b) := ht.continuous.comp_continuousOn h.smooth.continuousOn
  have hd (x) (hx : x ∈ Ioo a b) : MDifferentiableAt 𝓘(ℝ, ℝ) I γ x :=
    (h.smooth.contMDiffAt (Icc_mem_nhds hx.1 hx.2)).mdifferentiableAt (by simp)
  have he (x) (hx : x ∈ Ioo a b) : DifferentiableAt ℝ (t ∘ γ) x :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((ht _).mdifferentiableAt (by simp)).comp x (hd x hx))
  refine Introduction.AtlasBackground.positive_increment h.lt hc
    (fun x hx => (he x hx).differentiableWithinAt) (fun x hx => ?_)
  have hf := (h.tangent x (Ioo_subset_Icc_self hx)).clock_pos hg (hn _)
  rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hf
  have heq := mfderiv_comp x ((ht _).mdifferentiableAt (by simp)) (hd x hx)
  rw [mfderiv_eq_fderiv] at heq
  rw [deriv,heq]
  exact hf

theorem Curve.clock_strict (hg : SmoothMetric I g) (ht : ContMDiff I 𝓘(ℝ, ℝ) 1 t)
    (hn : ∀ p, clockSquare I g t p < 0) (h : Curve I g (normal I g t) D γ) :
    StrictMonoOn (t ∘ γ) D.carrier := by
  suffices hs : ∀ {a b}, Pieces I g (normal I g t) γ a b → t (γ a) < t (γ b) from
    fun _ ha _ hb hab => hs (h.pieces _ ha _ hb hab)
  intro a b hγ
  induction hγ with
  | single h => exact h.clock_increment hg ht hn
  | append _ _ h₁ h₂ => exact h₁.trans h₂

end Curvature.Causal
