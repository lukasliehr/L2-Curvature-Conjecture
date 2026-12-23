import Curvature.Geometry.TimeCut.Composition
import Curvature.ProductSlab.Lengths
import Curvature.ProductSlab.PullbackMeasure
import Curvature.Recovery.AtomData.EntryProduct

/-!
# Settings pulled back along an étale map

For Lemma `st:fd179-1:atoms`. An étale map that carries the metric, the clock and the adapted frame
of one setting to those of another carries all scalar lengths, the null fields of the phases and the
measures of their levels. This holds for the wave product of a framed product on every closed
interval of times, with the leaf coordinates `(t,x)`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Recovery.AtomData

open Coarea (NullSetting)
open Connection (Setting)
open ProductSlab (Etale Window gradLen hessLen mixedLen secondLen)

section General

variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
  [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M]
  [ChartedSpace K N] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [IsManifold I ∞ M] [IsManifold J ∞ N] {g : BilinearField I M} {t : M → ℝ}
  {G : BilinearField J N} {τ : N → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The metric induced by a composition -/
theorem induced_comp {F' K' N' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] [TopologicalSpace K'] [TopologicalSpace N'] [ChartedSpace K' N']
    {J' : ModelWithCorners ℝ F' K'} {Ψ : N → M} {Ξ : N' → N} (hΨ : MDifferentiable J I Ψ)
    (hΞ : MDifferentiable J' J Ξ) (g : BilinearField I M) :
    inducedField J' J Ξ (inducedField J I Ψ g) = inducedField J' I (Ψ ∘ Ξ) g := by
  funext p
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [inducedField_apply,inducedField_apply,inducedField_apply,mfderiv_comp p (hΨ (Ξ p)) (hΞ p)]
  rfl

/-- The setting `C'` is the setting `C` seen through the étale map `Ψ`, with the same metric, clock
and adapted frame. -/
structure Pulled (C' : Setting J G τ) (C : Setting I g t) (Ψ : N → M) : Prop where
  etale : Etale J I Ψ
  metric : G = inducedField J I Ψ g
  clock : τ = t ∘ Ψ
  frame : ∀ p μ, mfderiv J I Ψ p (C'.e μ p) = C.e μ (Ψ p)

namespace Pulled

variable {C' : Setting J G τ} {C : Setting I g t} {Ψ : N → M} (h : Pulled C' C Ψ) {f : M → ℝ}
include h

section Scalars

variable (hf : SmoothScalar I f)
include hf

theorem smooth : SmoothScalar J (f ∘ Ψ) := h.etale.scalar hf

omit hf in
theorem lapse_map : lapse J G τ = lapse I g t ∘ Ψ := by
  obtain ⟨he,rfl,rfl,hC⟩ := h
  exact funext fun p => he.lapse C.metric.toSmoothMetric C.clock p

theorem d_map (p : N) : C'.d (f ∘ Ψ) p = C.d f (Ψ p) := by
  obtain ⟨he,rfl,rfl,hC⟩ := h
  exact he.d_map C C' hC p hf.mdifferentiable

theorem T_map : C'.T (f ∘ Ψ) = C.T f ∘ Ψ := by
  obtain ⟨he,rfl,rfl,hC⟩ := h
  exact funext fun p => he.T_map C C' hC p hf.mdifferentiable

theorem box_map : C'.box (f ∘ Ψ) = C.box f ∘ Ψ := by
  obtain ⟨he,rfl,rfl,hC⟩ := h
  exact funext fun p => he.box_map C C' hC p hf

theorem hessian_map (i j : Fin 3) (p : N) :
    C'.spatialHessian (f ∘ Ψ) i j p = C.spatialHessian f i j (Ψ p) := by
  have h₁ : (fun q => C'.d (f ∘ Ψ) q j) = (fun q => C.d f q j) ∘ Ψ :=
    funext fun q => congrFun (h.d_map hf q) j
  have h₂ := congrFun (h.d_map (ProductSlab.smooth_d C hf j) p) i
  have h₃ : C'.r i p = C.r i (Ψ p) := by
    obtain ⟨he,rfl,rfl,hC⟩ := h
    exact he.r_map C C' hC p i
  rw [Setting.spatialHessian,Setting.spatialHessian,h₁,h₂,h₃,h.d_map hf]

theorem gradLen_map : gradLen C' (f ∘ Ψ) = gradLen C f ∘ Ψ := funext fun p => by
  rw [gradLen,h.d_map hf]
  rfl

theorem hessLen_map : hessLen C' (f ∘ Ψ) = hessLen C f ∘ Ψ := funext fun p => by
  simp only [hessLen,h.hessian_map hf,Function.comp_apply]

theorem secondLen_map : secondLen C' (f ∘ Ψ) = secondLen C f ∘ Ψ := funext fun p => by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
  have h₁ : (fun q => C'.d (f ∘ Ψ) q j) = (fun q => C.d f q j) ∘ Ψ :=
    funext fun q => congrFun (h.d_map hf q) j
  rw [h₁,h.d_map (ProductSlab.smooth_d C hf j)]

theorem mixedLen_map : mixedLen C' (f ∘ Ψ) = mixedLen C f ∘ Ψ := funext fun p => by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
  have h₁ : (fun q => C'.d (f ∘ Ψ) q j) = (fun q => C.d f q j) ∘ Ψ :=
    funext fun q => congrFun (h.d_map hf q) j
  rw [h₁,h.T_map (ProductSlab.smooth_d C hf j)]
  rfl

end Scalars

/-! ### The levels of a phase -/

section Levels

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {D D' : Time.Domain} {P : D → Type*} [∀ r, TopologicalSpace (P r)]
  [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} {P' : D' → Type*}
  [∀ r, TopologicalSpace (P' r)] [∀ r, ChartedSpace V' (P' r)] {j' : ∀ r, P' r → N}
  {u : M → ℝ} {u' : N → ℝ} (n : NullSetting (V := V) I g D t P j u)
  (n' : NullSetting (V := V') J G D' τ P' j' u') (hu : u' = u ∘ Ψ)
include hu

/-- The future generators of the levels correspond to each other. -/
theorem generator_map (p : N) : mfderiv J I Ψ p (n'.L p) = n.L (Ψ p) := by
  obtain ⟨he,rfl,rfl,hC⟩ := h
  subst hu
  exact he.null_L n n' p

/-- The gradients along the sections of the levels correspond to each other. -/
theorem screen_map (hf : SmoothScalar I f) (p : N) :
    mfderiv J I Ψ p (n'.angular (f ∘ Ψ) p) = n.angular f (Ψ p) := by
  obtain ⟨he,rfl,rfl,hC⟩ := h
  subst hu
  exact he.null_angular n n' p hf

theorem ray_map (hf : SmoothScalar I f) (p : N) :
    mvfderiv J (f ∘ Ψ) p (n'.L p) = mvfderiv I f (Ψ p) (n.L (Ψ p)) := by
  obtain ⟨he,rfl,rfl,hC⟩ := h
  subst hu
  exact he.null_ray n n' p hf

theorem angular_map (hf : SmoothScalar I f) (p : N) :
    n'.angularLength (f ∘ Ψ) p = n.angularLength f (Ψ p) := by
  obtain ⟨he,rfl,rfl,hC⟩ := h
  subst hu
  exact he.null_angularLength n n' p hf

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
  [∀ r, SecondCountableTopology (P r)] [∀ r, IsManifold 𝓘(ℝ,V') ∞ (P' r)]
  [∀ r, MeasurableSpace (P' r)] [∀ r, BorelSpace (P' r)] [∀ r, SecondCountableTopology (P' r)]

/-- The measures of the levels agree over the times of the smaller interval. -/
theorem level_map (he : Topology.IsEmbedding Ψ) (hD : D'.carrier ⊆ D.carrier)
    (hr : ∀ p, t p ∈ D'.carrier → p ∈ range Ψ) (c : ℝ) :
    ((n'.nuL c).map Subtype.val).map Ψ =
      ((n.nuL c).map Subtype.val).restrict {p | t p ∈ D'.carrier} := by
  obtain ⟨hΨ,rfl,rfl,hC⟩ := h
  subst hu
  exact hΨ.level_measure n n' he hD hr c

end Levels

/-! ### Composition -/

/-- The pullback along a composition -/
theorem comp {F' K' N' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [TopologicalSpace K'] [TopologicalSpace N'] [ChartedSpace K' N']
    {J' : ModelWithCorners ℝ F' K'} [IsManifold J' ∞ N'] {G' : BilinearField J' N'} {τ' : N' → ℝ}
    {C'' : Setting J' G' τ'} {Ξ : N' → N} (h' : Pulled C'' C' Ξ) : Pulled C'' C (Ψ ∘ Ξ) := by
  have hd (p : N') : mfderiv J' I (Ψ ∘ Ξ) p =
      (mfderiv J I Ψ (Ξ p)).comp (mfderiv J' J Ξ p) :=
    mfderiv_comp p (h.etale.mdiff (Ξ p)) (h'.etale.mdiff p)
  refine ⟨⟨h'.etale.dim.trans h.etale.dim,h.etale.smooth.comp h'.etale.smooth,
    h.etale.extensions.comp h'.etale.extensions,fun p => ?_⟩,?_,?_,fun p μ => ?_⟩
  · rw [hd]
    exact (h.etale.invertible (Ξ p)).comp (h'.etale.invertible p)
  · rw [h'.metric,h.metric,induced_comp h.etale.mdiff h'.etale.mdiff]
  · rw [h'.clock,h.clock]
    rfl
  · rw [hd]
    exact (congrArg (mfderiv J I Ψ (Ξ p)) (h'.frame p μ)).trans (h.frame (Ξ p) μ)

end Pulled

end General

/-! ### The windows of a wave product -/

section Windows

open Angular (Space)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {Q : ProductSlab.Framed S}

/-- The clock at a point with the coordinates `(r,x)` is r. -/
theorem place_clock (P : FramedProduct C 0 S Λ) (W : Window S) (q : W.J × Space) :
    t (place P W q) = q.1.val := by
  refine (congrArg t (place_leaf P W q.1 q.2)).trans ?_
  exact (P.slab.level (timeOf P W q.1)).full.subset (mem_range_self q.2)

/-- On every window the setting of the wave product is the setting of the framed product. -/
theorem SameProduct.window (h : SameProduct Q P) (W : Window S) :
    Pulled (Q.setting W) C (place P W) := by
  have h₁ : Pulled Q.frame C (place P Q.full) :=
    ⟨h.etale,h.metric,funext fun q => (place_clock P Q.full q).symm,h.frame⟩
  exact h₁.comp (Ξ := Q.into W) ⟨Q.etale W,rfl,rfl,Q.setting_frame W⟩

end Windows

end Curvature.Recovery.AtomData
