import Curvature.Heat.Hermitian.Complexification.Bundle

/-!
# Smooth structure of the Hermitian complexification

For `st:fm039-1:closed-gradient-form`, verify smoothness of the complex
scalars and of the real part of the Hermitian metric. In a real
trivialization the metric has two identical diagonal blocks.
-/

open Filter MeasureTheory Bundle FiberBundle Module Set Topology
open scoped Bundle ContDiff InnerProductSpace Manifold

noncomputable section

namespace Curvature.Heat.Hermitian.Complexification

open Sobolev Complexified Plane.Fibre


variable {M : Type*} [TopologicalSpace M] (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (V : M → Type*) [TopologicalSpace (TotalSpace A V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [∀ x, FiniteDimensional ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
    {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    (I : ModelWithCorners ℝ D H) [ChartedSpace H M]

theorem chart_symm {a x : M} (hx : x ∈ (trivializationAt A V a).baseSet) (u : A × A) :
    (trivializationAt (A × A) (Fibres V) a).symm x u =
      ofPair ((trivializationAt A V a).symm x u.1) ((trivializationAt A V a).symm x u.2) := by
  let z := ofPair ((trivializationAt A V a).symm x u.1) ((trivializationAt A V a).symm x u.2)
  have he : (trivializationAt (A × A) (Fibres V) a (TotalSpace.mk' _ x z)).2 = u := by
    rw [chart_apply]
    simp only [z, realPart_ofPair, imag_ofPair, Trivialization.apply_mk_symm _ hx]
  conv_lhs => rw [← he]
  exact (trivializationAt (A × A) (Fibres V) a).symm_apply_apply_mk hx z

private def scalar (c : ℂ) (z : A × A) : A × A :=
  (c.re • z.1 - c.im • z.2, c.re • z.2 + c.im • z.1)

private theorem chart_smul {a x : M} (hx : x ∈ (trivializationAt A V a).baseSet)
    (c : ℂ) (z : Fibres V x) :
    (trivializationAt (A × A) (Fibres V) a (TotalSpace.mk' _ x (c • z))).2 =
      scalar A c (trivializationAt (A × A) (Fibres V) a (TotalSpace.mk' _ x z)).2 := by
  rw [chart_apply, chart_apply]
  let L := (trivializationAt A V a).continuousLinearEquivAt ℝ x hx
  change (L (realPart _ (c • z)), L (imag (c • z))) =
    scalar A c (L (realPart _ z), L (imag z))
  simp only [real_smul, imag_smul, map_sub, map_smul, map_add, scalar]

theorem smoothAction : SmoothAction I (A × A) (Fibres V) := by
  intro c p
  let S := I.prod 𝓘(ℝ,A × A)
  have hid : ContMDiffAt S S ∞ (id : TotalSpace (A × A) (Fibres V) → _) p := contMDiffAt_id
  obtain ⟨hb,hf⟩ := contMDiffAt_totalSpace.mp hid
  refine contMDiffAt_totalSpace.mpr ⟨hb, ?_⟩
  have hc : ContDiff ℝ ∞ (scalar A c) := by unfold scalar; fun_prop
  refine (hc.comp_contMDiffAt hf).congr_of_eventuallyEq ?_
  have hn := (trivializationAt A V p.1).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt A V p.1)
  exact (hb.continuousAt.eventually (eventually_mem_set.mpr hn)).mono fun z hz =>
    chart_smul A V hz c z.2

/-- Smoothness is equivalent to smoothness of both real components. -/
theorem smooth_iff (s : ∀ x, Fibres V x) :
    ContMDiff I (I.prod 𝓘(ℝ,A × A)) ∞ (fun x => TotalSpace.mk' (A × A) x (s x)) ↔
      ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun x => TotalSpace.mk' A x (realPart _ (s x))) ∧
      ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun x => TotalSpace.mk' A x (imag (s x))) := by
  simp only [ContMDiff, contMDiffAt_section, chart_apply, contMDiffAt_prod_module_iff,
    Function.comp_def, forall_and]

private theorem diagonal {a : M} {g : M → A →L[ℝ] A →L[ℝ] ℝ}
    (hg : ContMDiffAt I 𝓘(ℝ,A →L[ℝ] A →L[ℝ] ℝ) ∞ g a) (p : A × A →L[ℝ] A) :
    ContMDiffAt I 𝓘(ℝ,A × A →L[ℝ] A × A →L[ℝ] ℝ) ∞
      (fun x => (p.precomp ℝ).comp ((g x).comp p)) a :=
  contMDiffAt_const.clm_comp (hg.clm_comp contMDiffAt_const)

omit [TopologicalSpace M] in
private theorem real_pair (x : M) (u v u' v' : V x) :
    (Inner.rclikeToReal ℂ (Fibres V x)).inner (ofPair u v) (ofPair u' v') =
      ⟪u,u'⟫_ℝ + ⟪v,v'⟫_ℝ := by
  change (⟪ofPair u v,ofPair u' v'⟫_ℂ).re = _
  rw [Plane.Fibre.pairing]
  simp [real_inner_comm u', real_inner_comm v']

variable [hmetric : IsContMDiffRiemannianBundle I ∞ A V]

/-- The real metric of the complexified bundle is smooth in all ranks. -/
scoped instance metric :
    letI : ∀ x, InnerProductSpace ℝ (Fibres V x) := fun _ => InnerProductSpace.complexToReal
    IsContMDiffRiemannianBundle I ∞ (A × A) (Fibres V) := by
  letI : ∀ x, InnerProductSpace ℝ (Fibres V x) := fun _ => InnerProductSpace.complexToReal
  obtain ⟨g,hg,hge⟩ := hmetric.exists_contMDiff
  let G (x : M) : Fibres V x →L[ℝ] Fibres V x →L[ℝ] ℝ := innerSL ℝ
  refine ⟨G, ?_, fun _ _ _ => rfl⟩
  intro a
  rw [contMDiffAt_section]
  have hc := (contMDiffAt_section _).mp (hg a)
  have h₁ := diagonal A I hc (.fst _ _ _)
  have h₂ := diagonal A I hc (.snd _ _ _)
  refine (h₁.add h₂).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt A V a).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt A V a)] with x hx
  have hw : x ∈ (trivializationAt (A × A) (Fibres V) a).baseSet := hx
  have hr : x ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) a).baseSet := by simp
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change ContinuousLinearMap.inCoordinates (A × A) (Fibres V) (A × A →L[ℝ] ℝ)
      (fun x => Fibres V x →L[ℝ] ℝ) a x a x (G x) u v =
    let b := ContinuousLinearMap.inCoordinates A V (A →L[ℝ] ℝ) (fun x => V x →L[ℝ] ℝ)
      a x a x (g x)
    b u.1 v.1 + b u.2 v.2
  dsimp only
  rw [inCoordinates_apply_eq₂ hw hw hr, inCoordinates_apply_eq₂ hx hx hr,
    inCoordinates_apply_eq₂ hx hx hr, chart_symm A V hx, chart_symm A V hx]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, ← hge]
  exact real_pair V x _ _ _ _

end Curvature.Heat.Hermitian.Complexification
