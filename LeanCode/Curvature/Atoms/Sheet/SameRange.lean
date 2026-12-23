import Curvature.Atoms.FaceMeasure
import Curvature.Geometry.IsometricPullbacks.Volume

/-!
# Embedded surfaces with the same range

Two immersed embeddings with the same range differ by a diffeomorphism of their domains. For
the induced metrics it is an isometry, so both give the same measure on the range. This
identifies the area of a section of a null face with the area of the same set in the leaf,
for `st:strategyoftheproof:bootstrap` and `st:fd156-1:faces`.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms

variable {F K N V P Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} [IsManifold J ∞ N]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace P] [ChartedSpace V P] [IsManifold 𝓘(ℝ,V) ∞ P]
    [TopologicalSpace Q] [ChartedSpace V Q] [IsManifold 𝓘(ℝ,V) ∞ Q]
    {i : P → N} {k : Q → N}

local notation "D" => 𝓘(ℝ,V)

omit [IsManifold 𝓘(ℝ,V) ∞ P] in
/-- A continuous lift through an immersion is smooth. -/
theorem lift_smooth (hi : ContMDiff D J ∞ i) (hk : ContMDiff D J ∞ k)
    (dk : ∀ q, Function.Injective (mfderiv D J k q)) {f : P → Q} (hf : Continuous f)
    (he : k ∘ f = i) : ContMDiff D D ∞ f := by
  intro p
  obtain ⟨r,hr,hl⟩ := local_inverse hk dk (f p)
  have hp : k (f p) = i p := congrFun he p
  rw [hp] at hr
  refine (hr.comp p (hi p)).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually hl] with x hx
  exact hx.symm.trans (congrArg r (congrFun he x))

/-- Two immersed embeddings with the same range differ by a diffeomorphism. -/
theorem exists_diffeo (hi : ContMDiff D J ∞ i) (hk : ContMDiff D J ∞ k)
    (ei : Topology.IsEmbedding i) (ek : Topology.IsEmbedding k)
    (di : ∀ q, Function.Injective (mfderiv D J i q))
    (dk : ∀ q, Function.Injective (mfderiv D J k q)) (he : range i = range k) :
    ∃ e : P ≃ₘ^∞⟮D,D⟯ Q, k ∘ e = i := by
  let e := ei.toHomeomorph.trans ((Homeomorph.setCongr he).trans ek.toHomeomorph.symm)
  have h₁ : k ∘ e = i := funext fun p =>
    congrArg Subtype.val (ek.toHomeomorph.apply_symm_apply (Homeomorph.setCongr he _))
  have h₂ : i ∘ e.symm = k := by
    rw [← h₁]
    exact funext fun q => congrArg k (e.apply_symm_apply q)
  exact ⟨⟨e.toEquiv,lift_smooth hi hk dk e.continuous h₁,
    lift_smooth hk hi di e.symm.continuous h₂⟩,h₁⟩

variable [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ V)

/-- The diffeomorphism of the previous result preserves the induced volumes. -/
theorem exists_isometry {g : BilinearField J N} (hi : ContMDiff D J ∞ i) (hk : ContMDiff D J ∞ k)
    (ei : Topology.IsEmbedding i) (ek : Topology.IsEmbedding k)
    (di : ∀ q, Function.Injective (mfderiv D J i q))
    (dk : ∀ q, Function.Injective (mfderiv D J k q)) (he : range i = range k)
    (hg : IsRiemannian D (inducedField D J i g)) (hh : IsRiemannian D (inducedField D J k g)) :
    ∃ e : P ≃ₘ^∞⟮D,D⟯ Q, k ∘ e = i ∧
      MeasurePreserving e (hg.toSmoothMetric.volumeMeasure b) (hh.toSmoothMetric.volumeMeasure b) := by
  obtain ⟨e,h⟩ := exists_diffeo hi hk ei ek di dk he
  have hm : inducedField D D e (inducedField D J k g) = inducedField D J i g := by
    subst h
    funext p
    ext v w
    have hd (v) := mfderiv_comp_apply p (hk.mdifferentiable (by simp) (e p))
      (e.mdifferentiable (by simp) p) v
    exact congrArg₂ (fun x y => g (k (e p)) x y) (hd v).symm (hd w).symm
  exact ⟨e,h,IsometricPullback.measure_preserving e hg hh hm b⟩

end Curvature.Atoms
