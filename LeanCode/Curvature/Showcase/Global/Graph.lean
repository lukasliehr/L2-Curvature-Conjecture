import Curvature.Geometry.Causal
import Curvature.Introduction.CauchyRestriction.Clock
import Curvature.Showcase.Global.Joint

/-!
# Causal curves as graphs in the labels

A curve in the spacetime which is parametrized by the clock is a graph `s ↦ F(s,x(s))` over a curve
`x` in the labels. At interior times it is `C¹` if and only if `x` is `C¹`. Its velocity is
`n T + dF_s(x')`, of squared length `|x'|² - n²`. So a closed piece of the graph is future causal if
and only if `|x'| ≤ n`.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Showcase.Global

open Causal (Future Piece)
open Harmonic (X)
open Temporal (Leaf Parametrization Space ambient inclusion)

local notation "S₃" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold S₃ ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} (P : Parametrization I g J t F)

include P

/-- The graph of a `C¹` curve of labels is `C¹` at interior times. -/
theorem graph_contMDiffOn {K : Set ℝ} (hK : K ⊆ interior J.carrier) {x : ℝ → N}
    (hx : ContMDiffOn R₁ S₃ 1 x K) : ContMDiffOn R₁ I 1 (fun s => F (s,x s)) K := fun s hs =>
  (param_contMDiffAt P (hK hs) (x s)).comp_contMDiffWithinAt s
    (contMDiffWithinAt_id.prodMk (hx s hs))

/-- The velocity of the graph. -/
theorem graph_deriv {K : Set ℝ} {s : ℝ} (hs : s ∈ interior J.carrier) {x : ℝ → N}
    (hx : MDifferentiableWithinAt R₁ S₃ x K s) (hu : UniqueMDiffWithinAt R₁ K s) :
    mfderivWithin R₁ I (fun r => F (r,x r)) K s (1:ℝ) =
      P.column ⟨s,interior_subset hs⟩ (x s) 1 (mfderivWithin R₁ S₃ x K s (1:ℝ)) := by
  have hF := ((param_contMDiffAt P hs (x s)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hc := (hasMFDerivWithinAt_id (I := R₁) K s).prodMk hx.hasMFDerivWithinAt
  have h := hF.comp_hasMFDerivWithinAt s hc
  have he : mfderivWithin R₁ I (fun r => F (r,x r)) K s = _ := h.mfderivWithin hu
  rw [he]
  exact param_deriv P hs (x s) 1 (mfderivWithin R₁ S₃ x K s (1:ℝ))

variable [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)]

omit [IsManifold S₃ ∞ N] [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)] in
/-- The velocity of a graph is future causal if and only if `|w| ≤ n`. -/
theorem column_future_iff (h : Space I g J t) (s : J) (x : N) (w : TangentSpace S₃ x) :
    Future I g (normal I g t) (F (s.val,x)) (P.column s x 1 w) ↔
      P.metric s.val x w w ≤ lapse I g t (F (s.val,x)) ^ 2 := by
  have hg := h.slab.metric.toSmoothMetric
  have hn := h.slab.timelike (F (s.val,x))
  have hq := P.product_pair h s x 1 1 w w
  have hr : P.rate x s.val = lapse I g t (F (s.val,x)) := rfl
  rw [hr] at hq
  have hd : mvfderiv I t (F (s.val,x)) (P.column s x 1 w) = 1 := by
    have h₁ : mvfderiv I t (F (s.val,x))
        (show TangentSpace I (F (s.val,x)) from mfderiv S₃ I (ambient F s.val) x w) = 0 := by
      rw [P.tangent h s x]
      exact h.slab.dt_slice s (P.map s x) (mfderiv S₃ S₃ (P.map s) x w)
    rw [Parametrization.column,map_add,map_smul,h₁,hg.normalVelocity_clock hn,add_zero,
      smul_eq_mul,one_mul]
  have hv : g (F (s.val,x)) (normal I g t (F (s.val,x))) (P.column s x 1 w) < 0 := by
    rw [normal,map_smul (g (F (s.val,x))),smul_apply,smul_eq_mul,hg.gradient_pairing,hd,mul_one]
    exact neg_neg_of_pos (lapse_pos hn)
  constructor
  · intro hf
    have := hf.causal
    rw [hq] at this
    linarith
  · intro hw
    refine ⟨fun h₀ => ?_,?_,hv⟩
    · rw [h₀,map_zero] at hv
      exact lt_irrefl _ hv
    · rw [hq]
      linarith

/-- **Shared lemma.** A closed piece of the graph at interior times is a future causal piece if and
only if the curve of labels is `C¹` with speed at most the lapse. -/
theorem graph_piece_iff (h : Space I g J t) {a b : ℝ} (hab : a < b)
    (hK : Icc a b ⊆ interior J.carrier) {x : ℝ → N} :
    Piece I g (normal I g t) (fun s => F (s,x s)) a b ↔
      ContMDiffOn R₁ S₃ 1 x (Icc a b) ∧ ∀ s ∈ Icc a b,
        P.metric s (x s) (mfderivWithin R₁ S₃ x (Icc a b) s (1:ℝ))
          (mfderivWithin R₁ S₃ x (Icc a b) s (1:ℝ)) ≤ lapse I g t (F (s,x s)) ^ 2 := by
  have hu (s : ℝ) (hs : s ∈ Icc a b) : UniqueMDiffWithinAt R₁ (Icc a b) s :=
    (uniqueDiffOn_Icc hab).uniqueMDiffOn s hs
  have hv {s : ℝ} (hs : s ∈ Icc a b) (hx : ContMDiffOn R₁ S₃ 1 x (Icc a b)) :
      Future I g (normal I g t) (F (s,x s))
        (mfderivWithin R₁ I (fun r => F (r,x r)) (Icc a b) s (1:ℝ)) ↔
      P.metric s (x s) (mfderivWithin R₁ S₃ x (Icc a b) s (1:ℝ))
          (mfderivWithin R₁ S₃ x (Icc a b) s (1:ℝ)) ≤ lapse I g t (F (s,x s)) ^ 2 := by
    rw [graph_deriv P (hK hs) (hx.mdifferentiableOn one_ne_zero s hs) (hu s hs)]
    exact column_future_iff P h ⟨s,interior_subset (hK hs)⟩ (x s) _
  constructor
  · intro hp
    have hx : ContMDiffOn R₁ S₃ 1 x (Icc a b) := by
      have hl : ContMDiffOn R₁ S₃ 1 (P.label ∘ fun s => F (s,x s)) (Icc a b) := fun s hs =>
        (label_contMDiffAt P h (by
          change t (F (s,x s)) ∈ _
          rw [P.level s (interior_subset (hK hs))]
          exact hK hs)).comp_contMDiffWithinAt s (hp.smooth s hs)
      exact hl.congr fun s hs => (P.label_map ⟨s,interior_subset (hK hs)⟩ (x s)).symm
    exact ⟨hx,fun s hs => (hv hs hx).mp (hp.tangent s hs)⟩
  · rintro ⟨hx,hb⟩
    exact ⟨hab,graph_contMDiffOn P hK hx,fun s hs => (hv hs hx).mpr (hb s hs)⟩

end Curvature.Showcase.Global
