import Curvature.Exterior.ScaledPhase.Germs
import Curvature.Optical.NormalizedPhase.AngleInverse

/-!
# Inverses with parameters up to the caps

For `st:fd116-1:coefficients`. The inverse of a family of slice maps, which depends smoothly on the
time up to the caps and on further parameters, has local extensions which are smooth in all
variables. The local inverses agree with the given one by bijectivity at fixed parameters.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open NormalizedPhase (triangular_invertible)
open Slab (side Germ germ_iff)

variable {I : Set ℝ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : Set Y} {f g : ℝ × E × Y → E}

/-- Smoothness up to the caps of the inverse with parameters. -/
theorem germ_inverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] (hW : IsOpen W)
    (hf : ∀ t ∈ I, ∀ x, ∀ θ ∈ W, Germ I f (t,x,θ))
    (hd : ∀ t ∈ I, ∀ x, ∀ θ ∈ W, (fderiv ℝ (fun z => f (t,z,θ)) x).IsInvertible)
    (left : ∀ t ∈ I, ∀ θ ∈ W, ∀ x, g (t,f (t,x,θ),θ) = x)
    (right : ∀ t ∈ I, ∀ θ ∈ W, ∀ y, f (t,g (t,y,θ),θ) = y) {t : ℝ} (ht : t ∈ I) (y : E) {θ : Y}
    (hθ : θ ∈ W) : Germ I g (t,y,θ) := by
  let x := g (t,y,θ)
  obtain ⟨U,u,ho,hu0,hu,he⟩ := (hf t ht x θ hθ).open_extension
  have hD : IsOpen {z : ℝ × E × Y | z.2.2 ∈ W} := hW.preimage (continuous_snd.comp continuous_snd)
  let O : Set (ℝ × E × Y) := U ∩ {z | z.2.2 ∈ W}
  have hO : IsOpen O := ho.inter hD
  let A := fun z : ℝ × E × Y => (f z,z.2.2)
  let B := fun z : ℝ × E × Y => (u z,z.2.2)
  have hB : ContDiffOn ℝ ∞ B O := (hu.mono inter_subset_left).prodMk
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hBA : EqOn B A (O ∩ (I ×ˢ univ)) := fun z hz =>
    Prod.ext (he ⟨⟨hz.2.1,mem_univ _⟩,hz.1.1⟩) rfl
  have hax : f (t,x,θ) = y := right t ht θ hθ y
  have hdu : HasFDerivAt (fun z : E × Y => u (t,z))
      ((fderiv ℝ u (t,x,θ)).comp (.inr ℝ ℝ (E × Y))) (x,θ) :=
    ((hu.contDiffAt (ho.mem_nhds hu0)).differentiableAt (by simp)).hasFDerivAt.comp (x,θ)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (x,θ))
  have hi : (fderiv ℝ (fun z : E × Y => B (t,z)) (x,θ)).IsInvertible := by
    have hb : HasFDerivAt (fun z : E × Y => B (t,z)) _ (x,θ) :=
      hdu.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,θ)))
    rw [hb.fderiv]
    refine triangular_invertible ?_
    have h1 := hdu.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x θ)
    have h2 : (fun z : E => u (t,z,θ)) =ᶠ[𝓝 x] fun z => f (t,z,θ) := by
      have hc : ContinuousAt (fun z : E => (t,z,θ)) x := by fun_prop
      filter_upwards [hc (ho.mem_nhds hu0)] with z hz
      exact he ⟨⟨ht,mem_univ _⟩,hz⟩
    have h4 := hd t ht x θ hθ
    rw [← h2.fderiv_eq] at h4
    have h5 : fderiv ℝ (fun z : E => u (t,z,θ)) x = _ := h1.fderiv
    rwa [h5] at h4
  obtain ⟨e,-,-,-,hp,-,hsym,htime,-,-,-,hinv⟩ :=
    time_local_inverse (J := I) (F := A) hO ⟨⟨hu0,hθ⟩,ht,mem_univ _⟩ hB hBA hi
  have hp' : (t,y,θ) ∈ e.target := by
    have hq : ((t,x,θ).1,A (t,x,θ)) = (t,y,θ) := by
      change (t,f (t,x,θ),θ) = _
      rw [hax]
    rwa [hq] at hp
  refine ⟨e.target ∩ {z | z.2.2 ∈ W},fun z => (e.symm z).2.1,e.open_target.inter hD,⟨hp',hθ⟩,
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn (hsym.mono inter_subset_left),?_⟩
  have hn : ∀ᶠ z in 𝓝[side I (E × Y)] (t,y,θ), z ∈ e.target ∩ {z | z.2.2 ∈ W} :=
    mem_nhdsWithin_of_mem_nhds ((e.open_target.inter hD).mem_nhds ⟨hp',hθ⟩)
  filter_upwards [hn,self_mem_nhdsWithin] with z hz hzI
  have hr : (z.1,A (e.symm z)) = z := by
    have hh := hinv.2 ⟨hz.1,hzI⟩
    change ((e.symm z).1,A (e.symm z)) = z at hh
    rwa [htime z hz.1] at hh
  have h2 : f (e.symm z) = z.2.1 := congrArg (fun w : ℝ × E × Y => w.2.1) hr
  have h3 := congrArg (fun w : ℝ × E × Y => w.2.2) hr
  change (e.symm z).2.2 = z.2.2 at h3
  change (e.symm z).2.1 = g (z.1,z.2.1,z.2.2)
  rw [← h2]
  change _ = g (z.1,f ((e.symm z).1,(e.symm z).2.1,(e.symm z).2.2),z.2.2)
  rw [h3,htime z hz.1,left z.1 hzI.1 _ hz.2]

end Curvature.Optical.MassiveShear
