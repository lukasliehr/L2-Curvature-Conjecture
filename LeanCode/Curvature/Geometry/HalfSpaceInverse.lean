import Curvature.Geometry.LocalInverse
import Curvature.Geometry.CapJets
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Smooth inverses preserving a half-space

Part 5, `st:fm029-2:half-space` (2). The face is cut out by a linear functional.
Monotonicity on lines parallel to a fixed transverse vector gives the required
sign on a suitably smaller source.
-/

open Set Metric
open scoped ContDiff

namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : E →L[ℝ] ℝ} {n p : E} {f : E → E} {W : Set E}

theorem halfSpace_sign (hn : τ n = 1) (hp : τ p = 0)
    (hW : IsOpen W) (hpW : p ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (hface : ∀ x ∈ W, τ x = 0 → τ (f x) = 0)
    (hpos : 0 < τ (fderiv ℝ f p n)) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, (0 ≤ τ (f x) ↔ 0 ≤ τ x) := by
  let d := fun x => τ (fderiv ℝ f x n)
  have hd : ContinuousOn d W := τ.continuous.comp_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (hd.isOpen_inter_preimage hW isOpen_Ioi) p ⟨hpW, hpos⟩
  let π := fun x => x + (-τ x) • n
  have hc : Continuous π := continuous_id.add (τ.continuous.neg.smul continuous_const)
  refine ⟨ball p r ∩ π ⁻¹' ball p r, isOpen_ball.inter (isOpen_ball.preimage hc),
    ⟨mem_ball_self hr, show π p ∈ ball p r by simpa [π, hp] using mem_ball_self (x := p) hr⟩,
    fun _ hx => (hball hx.1).1, ?_⟩
  intro x hx
  let γ := fun t : ℝ => x + t • n
  let D := γ ⁻¹' ball p r
  have hD : Convex ℝ D := by
    intro a ha b hb u v hu hv huv
    have H := convex_ball p r (show γ a ∈ ball p r from ha)
      (show γ b ∈ ball p r from hb) hu hv huv
    change γ (u • a + v • b) ∈ ball p r
    rw [show γ (u • a + v • b) = u • γ a + v • γ b by
      unfold γ
      rw [smul_eq_mul, smul_eq_mul, smul_add, smul_add v x, smul_smul, smul_smul]
      rw [add_smul (u * a), add_add_add_comm, ← add_smul u v, huv, one_smul]]
    exact H
  have hγ (t : ℝ) : HasDerivAt γ n t := by
    simpa [γ] using ((hasDerivAt_id' t).smul_const n).const_add x
  have hF (t : ℝ) (ht : t ∈ D) :
      HasDerivAt (fun z => τ (f (γ z))) (d (γ t)) t := by
    have hdf := (hf.contDiffAt (hW.mem_nhds (hball ht).1)).differentiableAt (by simp)
    exact τ.hasFDerivAt.comp_hasDerivAt t (hdf.hasFDerivAt.comp_hasDerivAt t (hγ t))
  have hm : StrictMonoOn (fun t => τ (f (γ t))) D := by
    apply strictMonoOn_of_deriv_pos hD
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    intro t ht
    rw [(hF t (interior_subset ht)).deriv]
    exact (hball (show t ∈ D from interior_subset ht)).2
  have h0 : (0 : ℝ) ∈ D := by simpa [D, γ] using hx.1
  have hπ : -τ x ∈ D := hx.2
  have he : τ (f (γ (-τ x))) = 0 := hface _ (hball hπ).1 (by simp [γ, hn])
  simpa only [he, γ, zero_smul, add_zero, neg_nonpos] using hm.le_iff_le hπ h0

/-- Smooth local inverse mapping both sides of the face to the corresponding sides. -/
theorem halfSpaceInverse [FiniteDimensional ℝ E] (hn : τ n = 1) (hp : τ p = 0)
    (hW : IsOpen W) (hpW : p ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (hface : ∀ x ∈ W, τ x = 0 → τ (f x) = 0)
    (hinj : Function.Injective (fderiv ℝ f p)) (hpos : 0 < τ (fderiv ℝ f p n)) :
    ∃ e : OpenPartialHomeomorph E E, ⇑e = f ∧ p ∈ e.source ∧ e.source ⊆ W ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      e '' (e.source ∩ {x | 0 ≤ τ x}) = e.target ∩ {y | 0 ≤ τ y} := by
  obtain ⟨U, hU, hpU, hUW, he⟩ := halfSpace_sign hn hp hW hpW hf hface hpos
  obtain ⟨e, he', ha, hs, h₁, h₂⟩ :=
    smoothLocalInverse_of_injective hU hpU (hf.mono hUW) (by simp) hinj
  refine ⟨e, he', ha, hs.trans hUW, h₁, h₂, ?_⟩
  subst f
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨e.map_source hx, (he x (hs hx)).mpr hx'⟩
  · rintro ⟨hy, hy'⟩
    refine ⟨e.symm y, ⟨e.map_target hy, (he _ (hs (e.map_target hy))).mp ?_⟩, e.right_inv hy⟩
    rwa [e.right_inv hy]

/-- The Euclidean statement of `st:fm029-2:half-space` (2) with the normal
coordinate indexed by zero. -/
theorem euclideanHalfSpaceInverse {d : ℕ} [NeZero d]
    {p : EuclideanSpace ℝ (Fin d)} {W : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : p 0 = 0) (hW : IsOpen W) (hpW : p ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    (hface : ∀ x ∈ W, x 0 = 0 → f x 0 = 0) (hinj : Function.Injective (fderiv ℝ f p))
    (hpos : 0 < fderiv ℝ f p (EuclideanSpace.single 0 1) 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
      ⇑e = f ∧ p ∈ e.source ∧ e.source ⊆ W ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      e '' (e.source ∩ {x | 0 ≤ x 0}) = e.target ∩ {y | 0 ≤ y 0} :=
  halfSpaceInverse (τ := EuclideanSpace.proj (0 : Fin d)) (n := EuclideanSpace.single 0 1)
    (by change EuclideanSpace.single (0 : Fin d) (1 : ℝ) 0 = 1; simp) hp hW hpW hf hface hinj hpos

end Curvature
