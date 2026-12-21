import Curvature.Heat.Hermitian.Complexification.Connection

/-!
# Smoothness and compatibility of the extended connection

In `st:fm039-1:closed-gradient-form`, the local representative of the
covariant derivative on the complexification is the pair of its real
representatives. The real part of the Hermitian pairing satisfies the
connection product rule by applying it to each of the two summands.
-/

open Filter MeasureTheory Bundle FiberBundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Curvature.Heat.Hermitian.Complexification

open Sobolev Complexified Plane.Fibre

variable {M E H : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [∀ x, FiniteDimensional ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] [IsManifold I ∞ M]
    (D : CovariantDerivative I A V)

local instance realStructure (x : M) : InnerProductSpace ℝ (Fibres V x) :=
  InnerProductSpace.complexToReal

private theorem connection_chart {a x : M} (hx : x ∈ (trivializationAt A V a).baseSet)
    (s : ∀ x, Fibres V x) (v : E) :
    (trivializationAt (E →L[ℝ] A × A) (fun y => TangentSpace I y →L[ℝ] Fibres V y) a
      (TotalSpace.mk' _ x (connection D s x))).2 v =
    ((trivializationAt (E →L[ℝ] A) (fun y => TangentSpace I y →L[ℝ] V y) a
      (TotalSpace.mk' _ x (D (re s) x))).2 v,
      (trivializationAt (E →L[ℝ] A) (fun y => TangentSpace I y →L[ℝ] V y) a
      (TotalSpace.mk' _ x (D (im s) x))).2 v) := by
  have hw : x ∈ (trivializationAt (A × A) (Fibres V) a).baseSet := hx
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hw,
    Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx, chart_apply,
    connection_apply, realPart_ofPair, imag_ofPair]

theorem smooth (hd : Current.SmoothConnection D) : Current.SmoothConnection (connection D) := by
  intro U ho
  constructor
  intro s hs
  have hparts (x : M) (hx : x ∈ U) :
      ContMDiffWithinAt I (I.prod 𝓘(ℝ,A)) (∞ + 1)
        (fun y => TotalSpace.mk' A y (re s y)) U x ∧
      ContMDiffWithinAt I (I.prod 𝓘(ℝ,A)) (∞ + 1)
        (fun y => TotalSpace.mk' A y (im s y)) U x := by
    have hh := hs x hx
    simp only [contMDiffWithinAt_section, chart_apply, contMDiffWithinAt_prod_module_iff,
      Function.comp_def, re, im] at hh ⊢
    exact hh
  have hr := (hd U ho).contMDiff (σ := re s) (fun x hx => (hparts x hx).1)
  have hi := (hd U ho).contMDiff (σ := im s) (fun x hx => (hparts x hx).2)
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  have hu := ho.mem_nhds hx
  have h₁ := (contMDiffAt_section _).mp (hr.contMDiffAt hu)
  have h₂ := (contMDiffAt_section _).mp (hi.contMDiffAt hu)
  let Δ := (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
  rw [contMDiffAt_section]
  refine ((h₁.clm_prodMap h₂).clm_comp (contMDiffAt_const (c := Δ))).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt A V x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt A V x)] with y hy
  exact ContinuousLinearMap.ext (connection_chart D hy s)

omit [TopologicalSpace M] in
private theorem real_part (x : M) (z w : Fibres V x) :
    ⟪z,w⟫_ℝ = ⟪realPart _ z,realPart _ w⟫_ℝ + ⟪imag z,imag w⟫_ℝ := by
  change (⟪z,w⟫_ℂ).re = _
  rw [Plane.Fibre.pairing]
  simp [real_inner_comm (realPart _ w), real_inner_comm (imag w)]

variable [FiniteDimensional ℝ A] [ContMDiffVectorBundle ∞ A V I]
    [IsContMDiffRiemannianBundle I ∞ A V]

theorem compatible (hm : D.IsMetricCompatible) : (connection D).IsMetricCompatible := by
  apply (connection D).isMetricCompatible_iff.mpr
  intro x X s t _ hs ht
  obtain ⟨hr,hi⟩ := differentiable_iff.mp hs
  obtain ⟨hr',hi'⟩ := differentiable_iff.mp ht
  have he : (fun y => ⟪s y,t y⟫_ℝ) =
      fun y => ⟪re s y,re t y⟫_ℝ + ⟪im s y,im t y⟫_ℝ :=
    funext fun y => real_part y _ _
  rw [he, mvfderiv_fun_add (hr.inner_bundle hr') (hi.inner_bundle hi'), add_apply,
    hm.mvfderiv_inner_eq X hr hr', hm.mvfderiv_inner_eq X hi hi']
  dsimp only
  rw [connection_apply, connection_apply, real_part, real_part,
    realPart_ofPair, realPart_ofPair, imag_ofPair, imag_ofPair]
  unfold re im
  abel

end Curvature.Heat.Hermitian.Complexification
