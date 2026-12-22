import Curvature.Optical.NormalizedPhase.AngleCharts
import Curvature.Optical.TimeLocalInverse

/-!
# Inverses with time and angle as parameters

For the last part of Lemma `st:fd119-1:slice-transport`. Adjoin the chart coordinates of the
angle to the spatial variables. The differential of `(t,x,y) ↦ (t,f(t,x,y),y)` is block
triangular, so the time preserving local inverse exists up to the caps. It agrees with the
given global inverse because the slice maps are injective.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space ChartPlane)
open Slab (side Germ germ_iff)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {I : Set ℝ} {O : Set Sphere}

/-- Block triangular operators with invertible diagonal are invertible. -/
theorem triangular_invertible {A : E × F →L[ℝ] E}
    (hA : (A.comp (.inl ℝ E F)).IsInvertible) :
    (A.prod (.snd ℝ E F)).IsInvertible := by
  obtain ⟨a,ha⟩ := hA
  have hs (z : E × F) : A z = a z.1 + A (0,z.2) := by
    have h1 : a z.1 = A (z.1,0) := DFunLike.congr_fun ha z.1
    rw [h1,← map_add]
    simp
  let R : E × F →L[ℝ] E × F :=
    ((a.symm : E →L[ℝ] E).comp (.fst ℝ E F - (A.comp (.inr ℝ E F)).comp (.snd ℝ E F))).prod
      (.snd ℝ E F)
  refine .of_inverse (g := R) ?_ ?_
  · refine ContinuousLinearMap.ext fun z => Prod.ext ?_ rfl
    change A (a.symm (z.1 - A (0,z.2)),z.2) = z.1
    rw [hs]
    change a (a.symm (z.1 - A (0,z.2))) + A (0,z.2) = z.1
    rw [a.apply_symm_apply,sub_add_cancel]
  · refine ContinuousLinearMap.ext fun z => Prod.ext ?_ rfl
    change a.symm (A z - A (0,z.2)) = z.1
    rw [hs z,add_sub_cancel_right,a.symm_apply_apply]

/-- A smooth map with a smooth inverse has invertible differential. -/
theorem fderiv_invertible {f : E → F} {g : F → E} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) (x : E) :
    (fderiv ℝ f x).IsInvertible := by
  refine .of_inverse (g := fderiv ℝ g (f x)) ?_ ?_
  · have h := (hf (g (f x))).hasFDerivAt.comp (f x) (hg (f x)).hasFDerivAt
    rw [left] at h
    exact h.unique ((hasFDerivAt_id _).congr_of_eventuallyEq (.of_forall right))
  · exact ((hg (f x)).hasFDerivAt.comp x (hf x).hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (.of_forall left))

/-- The inverse of a family of slice diffeomorphisms which is smooth jointly with the angle is
smooth jointly with the angle. -/
theorem SmoothAngles.inverse [FiniteDimensional ℝ E] {f g : ℝ × E × Sphere → E} (hO : IsOpen O)
    (hf : SmoothAngles I O f) (hg : ∀ t ∈ I, ∀ θ ∈ O, Differentiable ℝ fun y => g (t,y,θ))
    (left : ∀ t ∈ I, ∀ θ ∈ O, ∀ x, g (t,f (t,x,θ),θ) = x)
    (right : ∀ t ∈ I, ∀ θ ∈ O, ∀ y, f (t,g (t,y,θ),θ) = y) : SmoothAngles I O g := by
  intro ξ hξ t ht y θ hs hθ
  let x := g (t,y,θ)
  let a := fun z : ℝ × E × ChartPlane => f (z.1,z.2.1,ξ.symm z.2.2)
  have ha : Germ I a (t,x,ξ θ) := hf ξ hξ t ht x θ hs hθ
  obtain ⟨U,u,ho,hu0,hu,he⟩ := ha.open_extension
  let D : Set ChartPlane := ξ.target ∩ ξ.symm ⁻¹' O
  have hD : IsOpen D := ξ.isOpen_inter_preimage_symm hO
  have hθ' : ξ θ ∈ D := ⟨ξ.map_source hs,by change ξ.symm (ξ θ) ∈ O; rwa [ξ.left_inv hs]⟩
  let W : Set (ℝ × E × ChartPlane) := U ∩ {z | z.2.2 ∈ D}
  have hW : IsOpen W := ho.inter (hD.preimage (continuous_snd.comp continuous_snd))
  let A := fun z : ℝ × E × ChartPlane => (a z,z.2.2)
  let B := fun z : ℝ × E × ChartPlane => (u z,z.2.2)
  have hB : ContDiffOn ℝ ∞ B W := (hu.mono inter_subset_left).prodMk
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hBA : EqOn B A (W ∩ (I ×ˢ univ)) := fun z hz =>
    Prod.ext (he ⟨⟨hz.2.1,mem_univ _⟩,hz.1.1⟩) rfl
  have hax : a (t,x,ξ θ) = y := by
    change f (t,g (t,y,θ),ξ.symm (ξ θ)) = y
    rw [ξ.left_inv hs,right t ht θ hθ]
  have hd : HasFDerivAt (fun z : E × ChartPlane => u (t,z))
      ((fderiv ℝ u (t,x,ξ θ)).comp (.inr ℝ ℝ (E × ChartPlane))) (x,ξ θ) :=
    ((hu.contDiffAt (ho.mem_nhds hu0)).differentiableAt (by simp)).hasFDerivAt.comp (x,ξ θ)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (x,ξ θ))
  have hi : (fderiv ℝ (fun z : E × ChartPlane => B (t,z)) (x,ξ θ)).IsInvertible := by
    have hb : HasFDerivAt (fun z : E × ChartPlane => B (t,z)) _ (x,ξ θ) :=
      hd.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,ξ θ)))
    rw [hb.fderiv]
    refine triangular_invertible ?_
    have h1 := hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (ξ θ))
    have h2 : (fun z : E => u (t,z,ξ θ)) =ᶠ[𝓝 x] fun z => f (t,z,θ) := by
      have hc : ContinuousAt (fun z : E => (t,z,ξ θ)) x := by fun_prop
      filter_upwards [hc (ho.mem_nhds hu0)] with z hz
      refine (he ⟨⟨ht,mem_univ _⟩,hz⟩).trans ?_
      change f (t,z,ξ.symm (ξ θ)) = _
      rw [ξ.left_inv hs]
    have h3 : Differentiable ℝ fun z => f (t,z,θ) :=
      ((hf.fixed hθ).spatial ht).differentiable (by simp)
    have h4 := fderiv_invertible h3 (hg t ht θ hθ) (left t ht θ hθ) (right t ht θ hθ) x
    rw [← h2.fderiv_eq] at h4
    have h5 : fderiv ℝ (fun z : E => u (t,z,ξ θ)) x = _ := h1.fderiv
    rwa [h5] at h4
  obtain ⟨e,-,-,-,hp,-,hsym,htime,-,-,hback,hinv⟩ :=
    time_local_inverse (J := I) (F := A) hW ⟨⟨hu0,hθ'⟩,ht,mem_univ _⟩ hB hBA hi
  have hp' : (t,y,ξ θ) ∈ e.target := by
    have hq : ((t,x,ξ θ).1,A (t,x,ξ θ)) = (t,y,ξ θ) := by
      change (t,a (t,x,ξ θ),ξ θ) = _
      rw [hax]
    rwa [hq] at hp
  refine ⟨e.target ∩ {z | z.2.2 ∈ D},fun z => (e.symm z).2.1,
    e.open_target.inter (hD.preimage (continuous_snd.comp continuous_snd)),⟨hp',hθ'⟩,
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn (hsym.mono inter_subset_left),?_⟩
  have hn : ∀ᶠ z in 𝓝[side I (E × ChartPlane)] (t,y,ξ θ), z ∈ e.target ∩ {z | z.2.2 ∈ D} :=
    mem_nhdsWithin_of_mem_nhds
      ((e.open_target.inter (hD.preimage (continuous_snd.comp continuous_snd))).mem_nhds ⟨hp',hθ'⟩)
  filter_upwards [hn,self_mem_nhdsWithin] with z hz hzI
  have hr : (z.1,A (e.symm z)) = z := by
    have hh := hinv.2 ⟨hz.1,hzI⟩
    change ((e.symm z).1,A (e.symm z)) = z at hh
    rwa [htime z hz.1] at hh
  have h2 : a (e.symm z) = z.2.1 := congrArg (fun w : ℝ × E × ChartPlane => w.2.1) hr
  have h3 := congrArg (fun w : ℝ × E × ChartPlane => w.2.2) hr
  change (e.symm z).2.2 = z.2.2 at h3
  change (e.symm z).2.1 = g (z.1,z.2.1,ξ.symm z.2.2)
  rw [← h2]
  change _ = g (z.1,f ((e.symm z).1,(e.symm z).2.1,ξ.symm (e.symm z).2.2),ξ.symm z.2.2)
  rw [h3,htime z hz.1,left z.1 hzI.1 _ hz.2.2]

end Curvature.Optical.NormalizedPhase
