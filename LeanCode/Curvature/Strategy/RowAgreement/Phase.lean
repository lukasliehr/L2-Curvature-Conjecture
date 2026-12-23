import Curvature.Strategy.RowAgreement.Slab
import Curvature.Optical.PhaseSlab.Faces
import Curvature.Dispersive.Rays.Regularity
import Curvature.Optical.AngularGeometry.ScreenNorm

/-!
# Phases which agree on a common time domain

For two optical phases on slabs which agree at the times of `I`, with the same values there, the
null frames, the first order optical data, the projected derivatives of screen tensors, the traces
and the screen lengths are the same at the times of `I`. The section areas agree as measures, and
the measures `dt dA_t` of the null hypersurfaces have the same restriction to `I`.
-/

open Set Filter Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace Curvature.Strategy.RowAgreement

open Optical
open Optical.Slab (side)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.AngularGeometry.PositivePhase
open Dispersive.Rays (nablaP nablaL)

variable {I J J' : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {D' : NormalSlab J' E M} {O : Set A}

/-- Two phases on slabs which agree at the times of `I`, with the same values there. -/
structure PhaseAgree (I : Time.Domain) (P : PositivePhase D G O) (P' : PositivePhase D' G O) :
    Prop extends SlabAgree I D D' where
  phase : ∀ t ∈ I.carrier, ∀ x, ∀ θ ∈ O, P.u (t,x,θ) = P'.u (t,x,θ)

namespace PhaseAgree

variable {P : PositivePhase D G O} {P' : PositivePhase D' G O} {p : ℝ × M} {θ : A}

theorem symm (h : PhaseAgree I P P') : PhaseAgree I P' P :=
  ⟨h.toSlabAgree.symm,fun t ht x θ hθ => (h.phase t ht x θ hθ).symm⟩

variable (h : PhaseAgree I P P') (hp : p.1 ∈ I.carrier) (hθ : θ ∈ O)
include h hp hθ

theorem gradU_eq : P.gradU p θ = P'.gradU p θ := by
  have h₁ : (fun x => P.phase θ (p.1,x)) = fun x => P'.phase θ (p.1,x) :=
    funext fun x => h.phase p.1 hp x θ hθ
  rw [PositivePhase.gradU,PositivePhase.gradU,NormalSlab.grad,NormalSlab.grad,h₁,
    h.metric p.1 hp]

theorem b_eq : P.b p θ = P'.b p θ := by
  rw [PositivePhase.b,PositivePhase.b,P.rate_eq (h.left hp) hθ,P'.rate_eq (h.right hp) hθ,
    h.gradU_eq hp hθ,h.length_eq hp]

theorem N_eq : P.N p θ = P'.N p θ := by
  rw [PositivePhase.N,PositivePhase.N,h.b_eq hp hθ,h.gradU_eq hp hθ]

theorem L_eq : P.L p θ = P'.L p θ := by
  rw [PositivePhase.L,PositivePhase.L,h.T_eq hp,h.N_eq hp hθ]

theorem B_eq : P.B p θ = P'.B p θ := by
  rw [PositivePhase.B,PositivePhase.B,h.T_eq hp,h.N_eq hp hθ]

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]

/-- The first order data of the phases agree, and so do all optical coefficients. -/
theorem jet_eq : P.jet p θ = P'.jet p θ := by
  have h₁ : D.cov p (fun q => P.L q θ) = D'.cov p (fun q => P'.L q θ) :=
    h.cov_eq (P.smooth_L hθ) (P'.smooth_L hθ) (fun t ht x => h.L_eq (p := (t,x)) ht hθ) hp
  have h₂ : (diff J P.logn p : ℝ × E →L[ℝ] ℝ) = diff J' P'.logn p :=
    h.diff_eq P.smooth_logn P'.smooth_logn (fun t ht x => congrArg Real.log (h.lapse t ht x)) hp
  have h₃ : (diff J (P.logb θ) p : ℝ × E →L[ℝ] ℝ) = diff J' (P'.logb θ) p :=
    h.diff_eq (P.smooth_logb hθ) (P'.smooth_logb hθ)
      (fun t ht x => congrArg Real.log (h.b_eq (p := (t,x)) ht hθ)) hp
  rw [PositivePhase.jet,PositivePhase.jet,h.metric_eq hp,h.T_eq hp,h.N_eq hp hθ,h.DT_eq hp,h₁,h₂,h₃]

theorem proj_eq : P.proj p θ = P'.proj p θ := congrArg Jet.proj (h.jet_eq hp hθ)

theorem tau_eq : PhaseSlab.tau P p θ = PhaseSlab.tau P' p θ := by
  rw [PhaseSlab.tau,PhaseSlab.tau,h.metric_eq hp,h.jet_eq hp hθ]

omit h hp in
private theorem bar_smooth {P : PositivePhase D G O} {r : ℕ}
    {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : P.JointTensor T) :
    SmoothTensor J fun q => pull (P.proj q θ) (T q θ) :=
  ((hT.comp (chart_mem_maximalAtlas θ) (preferred_angle hθ)).bar (preferred_angle hθ)).regular
    (preferred_angle hθ)

section Tensor

variable {r : ℕ} {T T' : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : P.JointTensor T)
    (hT' : P'.JointTensor T') (he : ∀ t ∈ I.carrier, ∀ x, T (t,x) θ = T' (t,x) θ)
include hT hT' he

/-- The covariant derivatives of the projected extensions agree. -/
theorem covT_bar_eq : D.covT p (fun q => pull (P.proj q θ) (T q θ)) =
    D'.covT p fun q => pull (P'.proj q θ) (T' q θ) :=
  h.covT_eq (bar_smooth hθ hT) (bar_smooth hθ hT')
    (fun t ht x => by rw [h.proj_eq (p := (t,x)) ht hθ,he t ht x]) hp

theorem DP_eq : P.DP θ (fun q => T q θ) p = P'.DP θ (fun q => T' q θ) p := funext fun X => by
  rw [PositivePhase.DP,PositivePhase.DP,h.proj_eq hp hθ,h.covT_bar_eq hp hθ hT hT' he]

theorem nablaP_eq : nablaP P θ (fun q => T q θ) p = nablaP P' θ (fun q => T' q θ) p := by
  have h₁ : D.covT p (PhaseSlab.bar P θ fun q => T q θ) =
      D'.covT p (PhaseSlab.bar P' θ fun q => T' q θ) := h.covT_bar_eq hp hθ hT hT' he
  rw [nablaP,nablaP,h.proj_eq hp hθ,h₁]

theorem nablaL_eq : nablaL P θ (fun q => T q θ) p = nablaL P' θ (fun q => T' q θ) p := by
  rw [nablaL,nablaL,h.DP_eq hp hθ hT hT' he,h.L_eq hp hθ]

end Tensor

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The screen lengths agree. -/
theorem size_eq {r : ℕ} (F : (ℝ × E) [×r]→L[ℝ] ℝ) : P.size p θ F = P'.size p θ F := by
  have h₁ (e) : P.ScreenPair p θ e ↔ P'.ScreenPair p θ e := by
    have h₂ (X : ℝ × E) : X ∈ P.plane p θ ↔ X ∈ P'.plane p θ := by
      rw [P.mem_plane,P'.mem_plane,h.metric_eq hp,h.T_eq hp,h.N_eq hp hθ]
    constructor
    · refine fun q => ⟨fun a => (h₂ _).mp (q.mem a),fun a c => ?_⟩
      rw [← h.metric_eq hp]
      exact q.pair a c
    · refine fun q => ⟨fun a => (h₂ _).mpr (q.mem a),fun a c => ?_⟩
      rw [h.metric_eq hp]
      exact q.pair a c
  have h₃ : P.somePair p θ = P'.somePair p θ := by
    classical
    have h₄ : P.ScreenPair p θ = P'.ScreenPair p θ := funext fun e => propext (h₁ e)
    unfold PositivePhase.somePair
    rw [h₄]
  rw [PositivePhase.size,PositivePhase.size,h₃]

end PhaseAgree

/-! ### The section areas and the face measures -/

section Measures

variable {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {D' : NormalSlab J' E M} {O : Set A}
    {P : PositivePhase D G O} {P' : PositivePhase D' G O} {θ : A}

private theorem area_congr {g g' : BilinearField 𝓘(ℝ,E) M} {f f' : M → ℝ}
    (r : Coarea.RegularLevel g univ f) (r' : Coarea.RegularLevel g' univ f') (hg : g = g')
    (hf : f = f') (v : ℝ) : (r.area v).map Subtype.val = (r'.area v).map Subtype.val := by
  subst hg hf
  rfl

/-- The section area at a time t depends only on the slice metric and the phase at this time. -/
theorem sectionArea_congr {t : ℝ} (ht : t ∈ J.carrier) (ht' : t ∈ J'.carrier) (hθ : θ ∈ O)
    (hg : D.h t = D'.h t) (hu : ∀ x, P.u (t,x,θ) = P'.u (t,x,θ)) (s : ℝ) :
    PhaseSlab.sectionArea P t s θ = PhaseSlab.sectionArea P' t s θ := by
  rw [PhaseSlab.sectionArea_eq P ht hθ,PhaseSlab.sectionArea_eq P' ht' hθ]
  exact area_congr _ _ hg (funext hu) s

/-- The section areas agree at the times of `I`. -/
theorem PhaseAgree.sectionArea_eq (h : PhaseAgree I P P') {t : ℝ} (ht : t ∈ I.carrier)
    (hθ : θ ∈ O) (s : ℝ) :
    PhaseSlab.sectionArea P t s θ = PhaseSlab.sectionArea P' t s θ :=
  sectionArea_congr (h.left ht) (h.right ht) hθ (h.metric t ht) (fun x => h.phase t ht x θ hθ) s

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology A] [MeasurableSpace A]
    [BorelSpace A]

private theorem face_apply (P : PositivePhase D G O) (h : I.carrier ⊆ J.carrier) (s : ℝ)
    {U : Set (ℝ × M)} (hU : MeasurableSet U) :
    (PhaseSlab.face P s θ).restrict (I.carrier ×ˢ univ) U = ∫⁻ t in I.carrier,
      ∫⁻ x, U.indicator 1 (t,x) ∂PhaseSlab.sectionArea P t s θ := by
  have hI : MeasurableSet I.carrier := PhaseSlab.carrier_measurable I
  have hV : MeasurableSet (U ∩ I.carrier ×ˢ univ) := hU.inter (hI.prod .univ)
  rw [Measure.restrict_apply hU,← lintegral_indicator_one hV,
    PhaseSlab.lintegral_face P (measurable_one.indicator hV)]
  have he : (fun t => ∫⁻ x, (U ∩ I.carrier ×ˢ univ).indicator (1 : ℝ × M → ℝ≥0∞) (t,x)
      ∂PhaseSlab.sectionArea P t s θ) = I.carrier.indicator fun t =>
        ∫⁻ x, U.indicator (1 : ℝ × M → ℝ≥0∞) (t,x) ∂PhaseSlab.sectionArea P t s θ := by
    funext t
    by_cases ht : t ∈ I.carrier
    · rw [indicator_of_mem ht]
      refine lintegral_congr fun x => ?_
      by_cases hx : (t,x) ∈ U
      · rw [indicator_of_mem hx,indicator_of_mem (s := U ∩ I.carrier ×ˢ univ)
          ⟨hx,ht,mem_univ _⟩]
      · rw [indicator_of_notMem hx,indicator_of_notMem (s := U ∩ I.carrier ×ˢ univ)
          fun q => hx q.1]
    · rw [indicator_of_notMem ht]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      exact indicator_of_notMem (fun q => ht q.2.1) _
  rw [he,setLIntegral_indicator hI,inter_eq_left.mpr h]

/-- The measures `dt dA_t` of the null hypersurfaces have the same restriction to the times of
`I`. -/
theorem PhaseAgree.face_eq (h : PhaseAgree I P P') (hθ : θ ∈ O) (s : ℝ) :
    (PhaseSlab.face P s θ).restrict (I.carrier ×ˢ univ) =
      (PhaseSlab.face P' s θ).restrict (I.carrier ×ˢ univ) := Measure.ext fun U hU => by
  rw [face_apply P h.left s hU,face_apply P' h.right s hU]
  refine setLIntegral_congr_fun (PhaseSlab.carrier_measurable I) fun t ht => ?_
  exact congrArg (fun μ : Measure M => ∫⁻ x, U.indicator (1 : ℝ × M → ℝ≥0∞) (t,x) ∂μ)
    (h.sectionArea_eq ht hθ s)

end Measures

end Curvature.Strategy.RowAgreement
