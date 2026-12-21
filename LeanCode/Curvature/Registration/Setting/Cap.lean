import Curvature.Registration.CapStart
import Curvature.Registration.Setting
import Curvature.Registration.Crossing.Map.Domain
import Curvature.Registration.SegmentJet.Basic
import Curvature.Geometry.TimeCut.Composition

/-!
# Starting a registration from a geometric comparison

Lemma 32.13 with the supplied reference manifold and terminal embedding.
Compose the geometric isometry with the reference chart. Uniqueness of
scalar transport then identifies the two maps on a relative open set.

See `st:fm034-2:cap-start`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {P : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace Target P] [IsManifold D₄ ∞ P]

variable {h : Physical I g J t F 0 T γ} {c : J} {R : Reference P}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}

namespace Registered

variable {d : Setting h c R} (f : Registered d) {W : Set M} {Φ : M → P}
    (hi : IsometryOn I D₄ g R.g W Φ) (hm : MapsTo Φ W R.y.source)
    (hu : MapsTo (R.y ∘ Φ) W d.U₁)
    (hf : ∀ p ∈ W, ∀ v, h.orientation.future p v → R.o.future (Φ p) (mfderiv I D₄ Φ p v))

include hi hm

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M] in
theorem chart_germ {p : M} (hp : p ∈ W) :
    Identification.SmoothAt I (R.y ∘ Φ) p := by
  have ha := mem_extChartAt_source (I := I) p
  obtain ⟨φ,U,A⟩ := hi.extensions _ hp _ _ ha (mem_extChartAt_source _)
  obtain ⟨ψ,V,B⟩ := Crossing.smoothAt_interior R.y.open_source R.smooth (hm hp)
    BoundarylessManifold.isInteriorPoint
  exact ⟨_,_,B.comp A ha⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M] in
theorem chart_deriv {p : M} (hp : p ∈ W) (v : TangentSpace I p) :
    mvfderiv I (R.y ∘ Φ) p v =
      (Atlas.differential R.chart (hm hp)) (mfderiv I D₄ Φ p v) :=
  DFunLike.congr_fun (mfderiv_comp p ((R.smooth.contMDiffAt
    (R.y.open_source.mem_nhds (hm hp))).mdifferentiableAt (by simp)) (hi.differentiable hp)) v

include hu hf

theorem chart_registration : R1 I g t (R.y ∘ Φ) R.G R.ν d.U₁ W := by
  refine h.registration_of_isometry hi.openSet hu ?_ ?_
  · intro p hp v w
    rw [chart_deriv hi hm hp,chart_deriv hi hm hp,Function.comp_apply,R.G_apply (hm hp),
      ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
    exact hi.metric p hp v w
  · intro p hp v hv
    have hh := (R.Future_chart (hm hp) ((Atlas.differential R.chart (hm hp))
      (mfderiv I D₄ Φ p v))).mpr (by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact hf p hp v hv)
    rw [chart_deriv hi hm hp,Function.comp_apply,R.isMetricOn.symm _ (R.y.map_source (hm hp))]
    exact ((R.future_iff (R.y.map_source (hm hp)) _).mp hh).2

theorem cap_start {K : Set (Leaf J t c)} (hK : IsCompact K) (hn : K.Nonempty)
    (hk : K ⊆ interior d.base) (hw : inclusion J t c '' K ⊆ W)
    (he : ∀ q ∈ d.base, q.val ∈ W → Φ q.val = d.ψ q ∧
      mfderiv I D₄ Φ q.val (normal I g t q.val) = R.T (Φ q.val)) :
    ∃ U : Set M, IsOpen U ∧ inclusion J t c '' K ⊆ U ∧ U ⊆ W ∧ EqOn f.Y (R.y ∘ Φ) U ∧
      ∀ L₀ : Set X, f.coord '' (inclusion J t c '' K) = {T} ×ˢ L₀ →
        InjOn f.coord (inclusion J t c '' K) →
        ∃ (p : M) (a : Temporal.ClockChart I J t p), p ∈ inclusion J t c '' K ∧
          ⇑a.e = f.coord ∧ inclusion J t c '' K ⊆ a.e.source ∧ a.e.source ⊆ U ∧
          ∃ δ : ℝ, 0 < δ ∧ (Icc 0 T ∩ Ioo (T-δ) (T+δ)) ×ˢ L₀ ⊆ a.e.target := by
  let V := interior d.base ∩ (inclusion J t c ⁻¹' W)
  have hc := (h.space.slab.smooth c).continuous
  have hv : IsOpen V := isOpen_interior.inter (hi.openSet.preimage hc)
  have hagree (q) (hq : q ∈ V) :
      (R.y ∘ Φ) q.val = d.Y₀ q ∧ pushedNormal I g t (R.y ∘ Φ) q.val = d.Y₁ q ∧
        d.Y₁ q = R.ν ((R.y ∘ Φ) q.val) := by
    have hq' := interior_subset hq.1
    have hm' : q.val ∈ W := hq.2
    obtain ⟨h₁,h₂⟩ := he q hq' hm'
    obtain ⟨h₃,h₄⟩ := d.traces hq'
    rw [h₃,h₄,Setting.target,Function.comp_apply,Function.comp_apply,← h₁,pushedNormal,
      chart_deriv hi hm hm',h₂,R.T_chart (hm hm')]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨U,hs,hh,hr,hy,_⟩ := h.cap_start d.smooth d.top hv (fun _ hx => hx.2)
    R.isMetricOn d.subV d.B_eq f.choice.A_smooth d.B_smooth f.choice.A_bound d.B_bound
    (d.fix f.choice) (R.ν_smooth.continuousOn.mono d.subV) f.line f.solution.smooth
    f.trace (fun _ hp => chart_germ hi hm hp) (chart_registration hi hm hu hf) hagree
  have hku : inclusion J t c '' K ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    exact hh q ⟨hk hq,hw (mem_image_of_mem _ hq)⟩
  exact ⟨U,hr.openSet,hku,hs,hy,fun _ hL hj =>
    h.cap_start_inverse d.smooth f.solution.smooth f.solution.extensions d.axis hr
      (hK.image hc) (hn.image _) hku hj hL⟩

end Registered
end Curvature.Registration
