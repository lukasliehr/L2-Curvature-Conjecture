import Curvature.Registration.Scalar.Labels

/-!
# Scalar registration on a smooth physical slab

Proposition 32.4. The value, tangential derivative and normal column
are specified on the actual terminal leaf. Uniqueness requires just
these data and the equations. The constructed pair additionally has
ambient smooth extensions, agrees with the full differential on the
terminal leaf, and solves the equations on each closed subsegment.

See `sc:registration:scalar-existence`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} {χ : OpenPartialHomeomorph N X} {s : ℝ} {x : N}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)] [∀ s : J, IsManifold S ∞ (Temporal.Leaf J t s)]
    {A : Target → Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    {Y : M → Target} {L : ∀ p : M, TangentSpace I p →L[ℝ] Target}
    (h : Physical I g J t F 0 T γ) (hs : h.Smooth)

open Temporal (Leaf inclusion)
local notation "D" => 𝓘(ℝ,Target)

variable {c : J} {u v : Leaf J t c → Target}

/-- The two equations and the three prescribed terminal traces. -/
structure Solves (h : Physical I g J t F 0 T γ) (c : J) (u v : Leaf J t c → Target)
    (A : Target → Target) (B : Target → Target →L[ℝ] Target →L[ℝ] Target)
    (Y : M → Target) (L : ∀ p : M, TangentSpace I p →L[ℝ] Target) : Prop where
  value : ∀ p : Leaf J t c, Y p.val = u p
  tangent : ∀ (p : Leaf J t c) w, L p.val (mfderiv S I (inclusion J t c) p w) = mvfderiv S u p w
  normal : ∀ p : Leaf J t c, L p.val (Curvature.normal I g t p.val) = v p
  line : ∀ x : N, ∀ s ∈ J.carrier,
    LineAt h.space.slab.metric.toSmoothMetric t (fun r => F (r,x))
      (fun r => Y (F (r,x))) (fun r => L (F (r,x))) A B J.carrier s

structure Solution (h : Physical I g J t F 0 T γ) (c : J) (u v : Leaf J t c → Target)
    (A : Target → Target) (B : Target → Target →L[ℝ] Target →L[ℝ] Target)
    (Y : M → Target) (L : ∀ p : M, TangentSpace I p →L[ℝ] Target) : Prop
    extends Solves h c u v A B Y L where
  smooth : ContMDiff I D ∞ Y
  extensions : HasChartExtensions I D Y
  linear : SmoothLinear I L
  terminal : ∀ p : Leaf J t c, mvfderiv I Y p.val = L p.val
  segment : ∀ x : N, ∀ a b, a < b → Icc a b ⊆ J.carrier → ∀ s ∈ Icc a b,
    LineAt h.space.slab.metric.toSmoothMetric t (fun r => F (r,x))
      (fun r => Y (F (r,x))) (fun r => L (F (r,x))) A B (Icc a b) s

variable (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (ha : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C) (hb : ∃ C : ℝ, ∀ x, ‖B x‖ ≤ C)
    (hc : c.val = T) (hu : ContMDiff S D ∞ u) (hv : ContMDiff S D ∞ v)
    (hf : ∀ p, A (v p) = v p)

include hs hA hB ha hb

theorem Solves.unique {Y' : M → Target} {L' : ∀ p : M, TangentSpace I p →L[ℝ] Target}
    (a : Solves h c u v A B Y L) (b : Solves h c u v A B Y' L') : Y = Y' ∧ L = L' := by
  have he (p : M) : Y p = Y' p ∧ L p = L' p := by
    obtain ⟨⟨r,x⟩,rfl⟩ := h.param.onto p
    have hl : L (F (c.val,x)) = L' (F (c.val,x)) := by
      refine linear_ext hs.1 c.property ((a.normal (h.slice c x)).trans (b.normal _).symm) ?_
      intro w
      erw [h.param.tangent h.space c x]
      exact (a.tangent (h.slice c x) _).trans (b.tangent _ _).symm
    have h₁ := a.line x
    have h₂ := b.line x
    simp only [h.interval] at h₁ h₂
    exact line_unique hs.1 h.interval h.lt hA hB ha hb h.interval.ge h₁ h₂
      (h.interval.le c.property) ((a.value (h.slice c x)).trans (b.value _).symm)
      hl r (h.interval.le r.property)
  exact ⟨funext fun p => (he p).1,funext fun p => (he p).2⟩

include hc hu hv hf in
theorem scalar_existence :
    ∃ (Y : M → Target) (L : ∀ p : M, TangentSpace I p →L[ℝ] Target),
      Solution h c u v A B Y L ∧
      ∀ Y' L', Solves h c u v A B Y' L' → Y' = Y ∧ L' = L := by
  obtain ⟨Y,L,he⟩ := glue hs.1 h.interval h.lt hA hB ha hb
    (hu.comp (h.slice c).contMDiff) (hv.comp (h.slice c).contMDiff) (fun x => hf _) h.param
  obtain ⟨hy,hg,hl⟩ := physical_smooth h hs he
  have top (p : Leaf J t c) : Y p.val = u p ∧
      L p.val (normal I g t p.val) = v p ∧ L p.val = mvfderiv I Y p.val := by
    obtain ⟨x,rfl⟩ := (h.slice c).surjective p
    have H := physical_top h hs he x
    rw [show F (T,x) = F (c.val,x) from by rw [hc]] at H
    exact H
  have ht (p : Leaf J t c) (w : TangentSpace S p) :
      L p.val (mfderiv S I (inclusion J t c) p w) = mvfderiv S u p w := by
    have he' : Y ∘ inclusion J t c = u := funext fun p => (top p).1
    have hd := mfderiv_comp p (hy.mdifferentiable (by simp) _)
      ((h.space.slab.smooth c).mdifferentiable (by simp) p)
    rw [he'] at hd
    rw [(top p).2.2]
    exact DFunLike.congr_fun hd.symm w
  have H : Solution h c u v A B Y L := {
    value p := (top p).1
    tangent := ht
    normal p := (top p).2.1
    line x s hr := physical_line h hs he x (Subset.refl _) hr (J.uniqueDiff _ hr)
    smooth := hy
    extensions := hg
    linear := hl
    terminal p := (top p).2.2.symm
    segment x a b hab hi s hr := physical_line h hs he x hi hr (uniqueDiffOn_Icc hab _ hr) }
  exact ⟨Y,L,H,fun _ _ h' => Solves.unique h hs hA hB ha hb h' H.toSolves⟩

end Curvature.Registration.Scalar
