import Curvature.Registration.SmallGraph.Start
import Curvature.Registration.Setting.Cap

/-!
# Small graphs after the terminal matching

For `st:fe001-1:graphs` combine the cap start, continuation, and
fixed-ball restriction. This result takes the registration data and
the geometric cap match as inputs. Constructing them for an arbitrary
model on its given open cylinder is a separate step.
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

namespace SmallGraph

open Sobolev (axis)

variable {d : Setting h c R} {f : Registered d} {a B A ε b : ℝ} {pstar : X → M}
    {ψ : Model → M} {η : Model → ℝ}

open Metric

theorem cap_of_matching (f : Registered d) {W : Set M} {Φ : M → P}
    (hi : IsometryOn I D₄ g R.g W Φ) (hm : MapsTo Φ W R.y.source)
    (hu : MapsTo (R.y ∘ Φ) W d.U₁)
    (hf : ∀ p ∈ W, ∀ v, h.orientation.future p v → R.o.future (Φ p) (mfderiv I D₄ Φ p v))
    (he : ∀ q ∈ d.base, q.val ∈ W → Φ q.val = d.ψ q ∧
      mfderiv I D₄ Φ q.val (normal I g t q.val) = R.T (Φ q.val))
    (q : X → Leaf J t c) (hc : ContinuousOn q (closedBall 0 4))
    (hq : MapsTo q (closedBall 0 4) (interior d.base))
    (hw : ∀ x ∈ closedBall (0:X) 4, (q x).val ∈ W)
    (hy : ∀ x ∈ closedBall (0:X) 4, d.target (q x) = Einstein.point 0 x)
    (hr : ∀ y ∈ R.V, y 0 = 0 → ∀ w, R.G y (axis 0) w = -w 0) :
    Cap f (fun x => (q x).val) := by
  let K := q '' closedBall (0:X) 4
  have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hc
  have hn : K.Nonempty := (nonempty_closedBall.mpr (by norm_num : (0:ℝ) ≤ 4)).image q
  have hs : inclusion J t c '' K ⊆ W := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hw x hx
  obtain ⟨U,ho,hk',hs',he',_⟩ := f.cap_start hi hm hu hf hk hn hq.image_subset hs he
  have hy' (x) (hx : x ∈ closedBall (0:X) 4) : f.Y (q x).val = Einstein.point 0 x :=
    (f.trace _).1.trans ((d.traces (interior_subset (hq hx))).1.trans (hy x hx))
  refine ⟨continuous_subtype_val.comp_continuousOn hc,?_,fun x hx =>
    congrArg (fun z : Target => z 0) (hy' x hx),?_,U,
    (Registered.chart_registration hi hm hu hf).congr ho hs' he',
    fun x hx => hk' ⟨_,⟨x,hx,rfl⟩,rfl⟩⟩
  · intro x hx
    apply Prod.ext
    · exact (q x).property.trans d.top
    · exact (congrArg Einstein.spacePart (hy' x hx)).trans (Einstein.spacePart_point _ _)
  · intro x hx
    have hz := d.traces (interior_subset (hq hx))
    have ht := d.target_mem (d.subset (interior_subset (hq hx)))
    have hh := hr _ ht (by rw [hy x hx]; rfl)
    rw [(f.trace _).2.1,hz.2]
    exact (R.ν_unique ht (by rw [hh]; simp [axis]) (R.time_future ht)
      (fun v hv => by rw [hh,hv,neg_zero])).symm

/-- All conclusions on the strip for a registered model and its
terminal cap. The same field and open neighbourhood work on every
leaf, including the two endpoints. -/
theorem graphs (ctrl : Control f a ε A B pstar) (cap : Cap f pstar) (hv : R.V = cylinder a 6) :
    ∃ (W : Set M) (φ : Model → M) (κ : Model → ℝ),
      R1 I g t f.Y R.G R.ν d.U₁ W ∧ InjOn f.Y W ∧ W = φ '' strip T ∧
      (∀ s : J, ∃ χ : OpenPartialHomeomorph (Leaf J t s) X,
        χ ∈ maximalAtlas S ∞ (Leaf J t s) ∧ χ.source = inclusion J t s ⁻¹' W ∧
        χ.target = ball 0 3 ∧ (∀ p : Leaf J t s, χ p = spatial f.Y p.val) ∧
        (∀ x ∈ ball (0:X) 3, (χ.symm x).val = φ (s.val,x)) ∧
        ContDiffOn ℝ ∞ (fun x => κ (s.val,x)) (ball (0:X) 3) ∧
        ∀ x ∈ ball (0:X) 3, f.Y (φ (s.val,x)) = Einstein.point (κ (s.val,x)) x ∧
          |κ (s.val,x)| < ε ∧ ‖fderiv ℝ (fun y => κ (s.val,y)) x‖ < ε ∧
          ‖pushedNormal I g t f.Y (φ (s.val,x)) - axis 0‖ ≤ 1/100) ∧
      (∀ x ∈ ball (0:X) 3, φ (T,x) = pstar x) ∧
      W ∩ t ⁻¹' {T} = pstar '' ball 0 3 ∧
      (∀ x ∈ ball (0:X) 3, f.Y (pstar x) = Einstein.point 0 x) ∧
      ∀ x ∈ ball (0:X) 1, ∀ s ∈ Icc 0 T,
        let q := F (s,h.param.label (pstar x))
        q ∈ W ∧ ‖spatial f.Y q‖ < 2 := by
  obtain ⟨ψ,η,φ,κ,br,ext,_,ht⟩ := ctrl.propagate (cap.start ctrl.height)
  have he (x : X) (hx : x ∈ ball (0:X) 3) := ht x ((mem_ball_zero_iff.mp hx).trans (by norm_num))
  refine ⟨_,φ,κ,strip_registration ctrl br ext,strip_injective ctrl br ext,rfl,?_,he,?_,?_,
    fun _ hx _ hs => transported_core ctrl ext ht (mem_ball_zero_iff.mp hx) hs⟩
  · intro s
    obtain ⟨χ,hχ,h₁,h₂,h₃,h₄⟩ := slice_chart ctrl br ext s
    have hs := h.interval.le s.property
    exact ⟨χ,hχ,h₁,h₂,h₃,h₄,height_smooth ctrl ext hs,fun x hx =>
      ⟨ext.on_ball.value _ (strip_subset ctrl (show (s.val,x) ∈ strip T from ⟨hs,hx⟩)),
        strip_estimates ctrl br ext hv hs hx⟩⟩
  · ext p
    constructor
    · rintro ⟨⟨⟨s,x⟩,hz,rfl⟩,hh⟩
      have hh' : s = T := (ext.on_ball.time _ (strip_subset ctrl hz)).symm.trans hh
      subst s
      exact ⟨x,hz.2,(he x hz.2).symm⟩
    · rintro ⟨x,hx,rfl⟩
      have hz : (T,x) ∈ strip T := ⟨right_mem_Icc.mpr h.lt.le,hx⟩
      rw [← he x hx]
      exact ⟨⟨_,hz,rfl⟩,ext.on_ball.time _ (strip_subset ctrl hz)⟩
  · intro x hx
    have hz : (T,x) ∈ strip T := ⟨right_mem_Icc.mpr h.lt.le,hx⟩
    rw [← he x hx,ext.on_ball.value _ (strip_subset ctrl hz),ext.terminal x (strip_subset ctrl hz).2]

end SmallGraph
end Curvature.Registration
