import Curvature.Atoms.WeakRegular.Lengths
import Curvature.Atoms.WeakRegular.Section
import Curvature.Geometry.EmbeddedClock
import Curvature.ProductSlab.Pullback

/-!
# Derivatives along a face through a local isometry

Let a null face lie in a manifold which maps by a local isometry to an ambient spacetime, as for a
closed time restriction of a slab. The length `|DU|` along the face, with the generator and an
orthonormal pair of the section as directions and the observer metric on values, is the same
expression with the ambient connection and the image directions. This is used for (H1) in
`st:fd149-2:predicates`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary Observer

local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)

variable {E F H K M N Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 3) Q] [IsManifold (𝓡∂ 3) ∞ Q]
    {g : BilinearField I M} {t : M → ℝ} {a b : ℝ} {Φ : N → M} {j : Q → N}

/-- The observer square `g(x,x) + 2g(T,x)²`. -/
def observerSq (g : BilinearField I M) (t : M → ℝ) (p : M) (x : TangentSpace I p) : ℝ :=
  g p x x + 2 * g p (normal I g t p) x ^ 2

omit [IsManifold (𝓡∂ 3) ∞ Q] in
/-- The derivative of an ambient field along the face, through the local isometry. -/
theorem derivative_etale (e : ProductSlab.Etale J I Φ) (hg : IsLorentzian I g)
    (h : NullFace J (inducedField J I Φ g) (t ∘ Φ) a b j)
    {Y : ∀ p : M, TangentSpace I p} (hY : SmoothField I Y) {Z : ∀ p : N, TangentSpace J p}
    (hZ : ∀ p, mfderiv J I Φ p (Z p) = Y (Φ p)) (q : Q) (w : TangentSpace A q) :
    mfderiv J I Φ (j q) (Hypersurface.derivativeAlong A J h.metric.toSmoothMetric j
        (fun q => Z (j q)) q w) =
      hg.toSmoothMetric.vectorDerivative Y (Φ (j q))
        (mfderiv J I Φ (j q) (mfderiv A J j q w)) := by
  have hj : MDifferentiableAt A J j q := h.smooth.mdifferentiable (by simp) q
  rw [h.metric.toSmoothMetric.derivativeAlong_restrict hj (e.field hY hZ)]
  exact e.derivative hg.toSmoothMetric hY hZ (j q) _

omit [IsManifold (𝓡∂ 3) ∞ Q] in
/-- The observer square through the local isometry. -/
theorem observer_etale (e : ProductSlab.Etale J I Φ) (hg : IsLorentzian I g)
    (ht : SmoothScalar I t) (h : NullFace J (inducedField J I Φ g) (t ∘ Φ) a b j)
    (q : Q) (x : TangentSpace J (j q)) :
    h.observer q x x = observerSq g t (Φ (j q)) (mfderiv J I Φ (j q) x) := by
  have hn := e.normal hg.toSmoothMetric ht (j q)
  have hs := hg.symm (Φ (j q))
  change inducedField J I Φ g (j q) x x + 2 * (inducedField J I Φ g (j q) x _ *
    inducedField J I Φ g (j q) x _) = _
  rw [inducedField_apply,inducedField_apply,hn,observerSq,hs (normal I g t (Φ (j q))),pow_two]

/-- The length of the derivative of an ambient field along the face. -/
theorem derivativeLength_etale (e : ProductSlab.Etale J I Φ) (hg : IsLorentzian I g)
    (ht : SmoothScalar I t) (h : NullFace J (inducedField J I Φ g) (t ∘ Φ) a b j)
    {Y : ∀ p : M, TangentSpace I p} (hY : SmoothField I Y) {Z : ∀ p : N, TangentSpace J p}
    (hZ : ∀ p, mfderiv J I Φ p (Z p) = Y (Φ p)) (q : Q) :
    let R := observerSq g t (Φ (j q))
    let D := hg.toSmoothMetric.vectorDerivative Y (Φ (j q))
    ∃ f : Fin 2 → TangentSpace I (Φ (j q)),
      (∀ i k, g (Φ (j q)) (f i) (f k) = if i = k then 1 else 0) ∧
      (∀ i, mvfderiv I t (Φ (j q)) (f i) = 0 ∧
        ∃ w : TangentSpace A q, mfderiv J I Φ (j q) (mfderiv A J j q w) = f i) ∧
      h.derivativeLength (fun q => Z (j q)) q ^ 2 =
        R (D (mfderiv J I Φ (j q) (h.L q))) + ∑ i, R (D (f i)) := by
  intro R D
  let s := (t ∘ Φ) (j q)
  let p : Section ((t ∘ Φ) ∘ j) s := ⟨q,rfl⟩
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  letI := tangent_finite S p
  letI := tangent_finite A q
  let ι : Section ((t ∘ Φ) ∘ j) s → Q := Subtype.val
  let γ := inducedField S J (j ∘ ι) (inducedField J I Φ g)
  have hγ : IsRiemannian S γ := h.section_metric s
  obtain ⟨c,hc⟩ := exists_ortho_frame (B := (γ p).toBilinForm) (fun u v => hγ.symm p u v)
    (fun v hv => hγ.positive p v hv) (d := 2) (by rw [tangent_finrank]; simp)
  have hj : MDifferentiableAt A J j q := h.smooth.mdifferentiable (by simp) q
  have hι : MDifferentiableAt S A ι p := (h.charts s).smooth.mdifferentiable (by simp) p
  have hd (v : TangentSpace S p) : mfderiv S J (j ∘ ι) p v =
      mfderiv A J j q (mfderiv S A ι p v) :=
    mfderiv_comp_apply p (g := j) (f := ι) hj hι v
  have hk (v : TangentSpace S p) : mfderiv S I (Φ ∘ j ∘ ι) p v =
      mfderiv J I Φ (j q) (mfderiv A J j q (mfderiv S A ι p v)) :=
    (mfderiv_comp_apply p (g := Φ) (f := j ∘ ι) (e.mdiff _) (hj.comp p hι) v).trans
      (congrArg _ (hd v))
  have ho (w : TangentSpace A q) : h.derivativePair (fun q => Z (j q)) q w w =
      R (D (mfderiv J I Φ (j q) (mfderiv A J j q w))) := by
    refine (h.observer_etale e hg ht q _).trans (congrArg R ?_)
    exact h.derivative_etale e hg hY hZ q w
  refine ⟨fun i => mfderiv J I Φ (j q) (mfderiv A J j q (mfderiv S A ι p (c i))),
    fun i k => ?_,fun i => ⟨?_,mfderiv S A ι p (c i),rfl⟩,?_⟩
  · have := hc i k
    change inducedField S J (j ∘ ι) (inducedField J I Φ g) p (c i) (c k) = _ at this
    rw [inducedField_apply,inducedField_apply] at this
    rw [← this]
    exact (congrArg₂ (fun u v => g (Φ (j q)) (mfderiv J I Φ (j q) u) (mfderiv J I Φ (j q) v))
      (hd _) (hd _)).symm
  · refine (congrArg (mvfderiv I t (Φ (j q))) (hk (c i)).symm).trans ?_
    exact level_tangent_in_kernel ht ((e.mdiff _).comp p (hj.comp p hι)) (fun y => y.property) _
  · rw [h.derivativeLength_sq]
    refine (h.trace_section s p _ c hc).trans ?_
    refine congrArg₂ (· + ·) ((ho _).trans ?_) (Finset.sum_congr rfl fun i _ => ho _)
    exact congrArg (fun x => R (D (mfderiv J I Φ (j q) x))) (h.d_generator q)

end Curvature.Atoms.NullFace
