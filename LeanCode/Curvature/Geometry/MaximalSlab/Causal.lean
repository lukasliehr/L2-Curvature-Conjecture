import Curvature.Geometry.MaximalSlab.Clock

/-!
# Causal curves and integral curves under slab rescaling

A causal curve keeps its own parameter domain and both endpoint filters.
Normal trajectories, in contrast, are parametrized by the changed clock.
The affine substitution differentiates on the physical side at the caps.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

open Causal

variable (c : ℝ) {r : ℝ} (hr : 0 < r)

omit [IsManifold (𝓡∂ 4) ∞ M] in
private theorem curve_mono {G : BilinearField A M}
    {T U : ∀ p : M, TangentSpace A p} {D : Time.Domain} {γ : ℝ → M}
    (ht : ∀ p v, Future A g T p v → Future A G U p v)
    (hc : Curve A g T D γ) : Curve A G U D γ := by
  refine ⟨hc.continuous,fun x hx y hy hxy => ?_⟩
  have H := hc.pieces x hx y hy hxy
  clear hx hy hxy
  induction H with
  | single h => exact .single ⟨h.lt,h.smooth,fun _ hu => ht _ _ (h.tangent _ hu)⟩
  | append _ _ h₁ h₂ => exact .append h₁ h₂

include hr in
omit [IsManifold (𝓡∂ 4) ∞ M] in
theorem curve_scale_iff (T : ∀ p : M, TangentSpace A p) (D : Time.Domain) (γ : ℝ → M) :
    Curve A ((r^2)⁻¹ • g) (r • T) D γ ↔ Curve A g T D γ := by
  have he (p : M) (v : TangentSpace A p) :
      Future A ((r^2)⁻¹ • g) (r • T) p v ↔ Future A g T p v := by
    have hc : 0 < (r^2)⁻¹ := by positivity
    have hm : (r^2)⁻¹ * g p v v ≤ 0 ↔ g p v v ≤ 0 := by
      simpa only [mul_zero] using (mul_le_mul_iff_right₀ hc (b := g p v v) (c := 0))
    have hd : ((r^2)⁻¹ • g) p ((r • T) p) v < 0 ↔ g p (T p) v < 0 := by
      change (r^2)⁻¹ * g p (r • T p) v < 0 ↔ _
      rw [map_smul (g p),smul_apply,smul_eq_mul]
      simpa only [mul_zero] using (show (r^2)⁻¹ * (r*g p (T p) v) <
        (r^2)⁻¹ * (r*0) ↔ _ from (mul_lt_mul_iff_right₀ hc).trans (mul_lt_mul_iff_right₀ hr))
    exact ⟨fun H => ⟨H.nonzero,hm.mp H.causal,hd.mp H.directed⟩,
      fun H => ⟨H.nonzero,hm.mpr H.causal,hd.mpr H.directed⟩⟩
  exact ⟨curve_mono (fun p v => (he p v).mp),curve_mono (fun p v => (he p v).mpr)⟩

theorem cauchy_scale (u : h.times c hr) :
    Cauchy A ((r^2)⁻¹ • g) (normal A ((r^2)⁻¹ • g) (scaleClock t c r)) ((A).boundary M)
      (fun p => scaleClock t c r p - (a-c)/r) (u.val - (a-c)/r) := by
  apply Cauchy.of_future
  intro D γ hγ hI
  have hn : normal A ((r^2)⁻¹ • g) (scaleClock t c r) = r • normal A g t :=
    funext (h.normal_scale c hr)
  rw [hn,curve_scale_iff hr] at hγ
  have H := (h.cauchy_time _ ((h.index c hr).symm u).property).future hγ hI
  simp only [sub_left_inj]
  have he (p) : scaleClock t c r p = u.val ↔ t p = ((h.index c hr).symm u).val :=
    iff_of_eq (congrFun (h.predicate c hr u) p)
  simpa only [he] using H

theorem orbit_scale {γ : ℝ → M} (H : Orbit A g t J.carrier γ) :
    Orbit A ((r^2)⁻¹ • g) (scaleClock t c r) (h.times c hr).carrier
      (fun u => γ (c+r*u)) := by
  let L := fun u => c+r*u
  have hm : MapsTo L (h.times c hr).carrier J.carrier := fun _ hu => (h.mem_times c hr).mp hu
  have hc : ContMDiff R R 1 L := contMDiff_iff_contDiff.mpr (by unfold L; fun_prop)
  refine ⟨H.path.comp hc.contMDiffOn hm,fun u hu => ?_,fun u hu => ?_⟩
  · rw [scaleClock,H.level _ (hm hu)]
    field_simp
    ring
  · have hd : HasDerivAt L r u := by
      simpa [L] using ((hasDerivAt_id' u).const_mul r).const_add c
    have hi := (h.times c hr).uniqueDiff
    have hh := mfderivWithin_comp u (H.path.mdifferentiableOn one_ne_zero _ (hm hu))
      (hc.contMDiffOn.mdifferentiableOn one_ne_zero _ hu) hm (hi.uniqueMDiffOn _ hu)
    rw [mfderivWithin_eq_fderivWithin,hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hi _ hu)] at hh
    refine (DFunLike.congr_fun hh (1:ℝ)).trans ?_
    let D : ℝ →L[ℝ] TangentSpace A (γ (L u)) := mfderivWithin R A γ J.carrier (L u)
    change D ((1:ℝ) • r) = _
    rw [one_smul,h.velocity_scale c hr]
    have he : D (r • (1:ℝ)) = r • normalVelocity A g t (γ (L u)) :=
      (map_smul D r 1).trans (congrArg (r • ·) (H.velocity _ (hm hu)))
    rwa [smul_eq_mul,mul_one] at he

theorem curve_scale (p : M) :
    ∃ γ : ℝ → M, γ (scaleClock t c r p) = p ∧
      Orbit A ((r^2)⁻¹ • g) (scaleClock t c r) (h.times c hr).carrier γ := by
  obtain ⟨γ,hp,H⟩ := h.orbit p
  refine ⟨_,?_,h.orbit_scale c hr H⟩
  change γ (c + r*((t p - c)/r)) = _
  rw [show c + r*((t p - c)/r) = t p by field_simp; ring,hp]

end Curvature.MaximalSlab
