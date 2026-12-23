import Curvature.Optical.MassiveShear.Coefficients.Recursion

/-!
# The phase as a symbol

For `st:fd116-1:coefficients`. On an angular patch the phase error `u - t - x·ω` has order `1/2`:
its round derivatives in the frame form a family with a closed angular recursion, and their spatial
derivatives decay by the exterior bounds.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Exterior.RoundJets (joint mixed length angular_zero)
open JetProducts (jet)
open Sharp (X)
open Sobolev (axis)

namespace Geometry

variable {S : ℝ} (G : Geometry S) (P : Patch)

/-- The phase in the coordinates of a patch. -/
def phaseA (z : ℝ × Space × X) : ℝ := G.phase.u (z.1,z.2.1,P.ang z.2.2)

/-- The phase error in the coordinates of a patch. -/
def errorA (z : ℝ × Space × X) : ℝ := G.error z.1 (z.2.1,P.ang z.2.2)

/-- The phase is smooth in every chart of the angles, up to the caps. -/
theorem phase_contDiffOn {ψ : OpenPartialHomeomorph Sphere X}
    (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,X) ∞ Sphere) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space × X => G.phase.u (z.1,z.2.1,ψ.symm z.2.2))
      (Icc 0 S ×ˢ univ ×ˢ ψ.target) := by
  rintro ⟨t,x,η⟩ ⟨ht,-,hη⟩
  have h := G.phase.smooth (chartAt Space x) (chart_mem_maximalAtlas x) ψ hψ t ht x
    (mem_chart_source _ x) (ψ.symm η) ⟨ψ.map_target hη,mem_univ _⟩
  rw [ψ.right_inv hη] at h
  exact (h.regular ⟨ht,mem_univ _⟩).mono fun z hz => ⟨hz.1,mem_univ _⟩

theorem phaseA_smooth : ContDiffOn ℝ ∞ (G.phaseA P) (G.box P.toWindow).dom :=
  (G.phase_contDiffOn P.atlas).mono fun _ hz => ⟨hz.1,hz.2.1,(P.inside hz.2.2).1⟩

theorem errorA_eq (z : ℝ × Space × X) : G.errorA P z =
    G.phaseA P z - z.1 - ⟪z.2.1,P.dir z.2.2⟫ := rfl

theorem errorA_smooth : ContDiffOn ℝ ∞ (G.errorA P) (G.box P.toWindow).dom :=
  ((G.phaseA_smooth P).sub contDiffOn_fst).sub
    ((contDiff_fst.comp contDiff_snd).contDiffOn.inner ℝ
      (P.dir_smooth.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun _ hz => hz.2.2))

/-- At a fixed time the phase error is smooth on `ℝ³ × 𝕊²`. -/
theorem error_smooth {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContMDiff ((𝓘(ℝ,Space)).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (G.error t) := by
  have hu : ContMDiff ((𝓘(ℝ,Space)).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
      fun z : Space × Sphere => G.phase.u (t,z.1,z.2) := by
    rintro ⟨x,θ⟩
    let ψ : OpenPartialHomeomorph Sphere X := chartAt X θ
    have hs : θ ∈ ψ.source := mem_chart_source X θ
    have h₁ : ContDiffAt ℝ ∞ (fun q : Space × X => G.phase.u (t,q.1,ψ.symm q.2)) (x,ψ θ) :=
      ((G.phase_contDiffOn (chart_mem_maximalAtlas θ)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun q (hq : q ∈ univ ×ˢ ψ.target) => ⟨ht,hq⟩).contDiffAt
          ((isOpen_univ.prod ψ.open_target).mem_nhds ⟨mem_univ _,ψ.map_source hs⟩)
    have h₂ : ContMDiffAt ((𝓘(ℝ,Space)).prod (𝓡 2)) 𝓘(ℝ,Space × X) ∞
        (fun z : Space × Sphere => (z.1,ψ z.2)) (x,θ) :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_of_mem_maximalAtlas
        (chart_mem_maximalAtlas θ) hs).comp (x,θ) contMDiffAt_snd)
    refine (h₁.contMDiffAt.comp (x,θ) h₂).congr_of_eventuallyEq ?_
    have hn : ∀ᶠ z : Space × Sphere in 𝓝 (x,θ), z.2 ∈ ψ.source :=
      continuous_snd.continuousAt.eventually_mem (ψ.open_source.mem_nhds hs)
    filter_upwards [hn] with z hz
    exact congrArg (fun ν => G.phase.u (t,z.1,ν)) (ψ.left_inv hz).symm
  have hi : ContMDiff ((𝓘(ℝ,Space)).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
      fun z : Space × Sphere => ⟪z.1,(z.2 : Space)⟫ := by
    have h₂ : ContMDiff ((𝓘(ℝ,Space)).prod (𝓡 2)) 𝓘(ℝ,Space × Space) ∞
        (fun z : Space × Sphere => (z.1,(z.2 : Space))) :=
      contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
    exact (contDiff_fst.inner ℝ contDiff_snd).contMDiff.comp h₂
  exact (hu.sub contMDiff_const).sub hi

theorem error_lift {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContDiffOn ℝ ∞ (Initial.Cap.Outer.lift (G.error t)) (univ ×ˢ ({0} : Set Space)ᶜ) :=
  (Initial.Cap.Outer.smooth_lift (G.error_smooth ht)).mono fun _ hz => hz.2

variable {G} (h : G.Exterior)
include h

private theorem error_decay (j n : ℕ) : ∃ C ρ : ℝ, ∀ (t : Icc 0 S) (x : Space), ρ ≤ ‖x‖ →
    ∀ ϑ ∈ P.K, ‖iteratedFDeriv ℝ n (fun y => P.comps (G.error t) j (y,ϑ)) x‖ ≤
      C * weight x ^ (-(1/2 + n : ℝ)) := by
  have key (σ : Fin n → Fin 3) : ∃ C ρ : ℝ, 0 ≤ C ∧ ∀ (q : Icc 0 S × X) (x : Space), ρ ≤ ‖x‖ →
      length (P.a (P.ang q.2)) (mixed (G.error q.1) (Weighted.multiplicity σ) j x (P.ang q.2)) ≤
        C * weight x ^ (-(1/2 + n : ℝ)) := by
    obtain ⟨C,hC⟩ := h.phase (Weighted.multiplicity σ) j
    refine dyadic_weight (by positivity) ⟨C,hC.mono fun i hi q x h₁ h₂ => ?_⟩
    refine (hi q.1 q.1.2 x h₁ h₂ (P.ang q.2) (P.a (P.ang q.2))).trans_eq ?_
    have he : (∑ m, Weighted.multiplicity σ m : ℕ) = n := Weighted.degree_multiplicity σ
    rw [he,neg_add']
  choose C ρ h₀ hC using key
  refine ⟨3^n * ∑ σ, C σ,∑ σ, |ρ σ|,fun t x hx ϑ hϑ => ?_⟩
  have hs : ContDiffAt ℝ ∞ (fun y => P.comps (G.error t) j (y,ϑ)) x :=
    (P.comps_smooth (G.error_lift t.2) j x (P.subset hϑ)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  refine (iterated_le_partials hs (B := (∑ σ, C σ) * weight x ^ (-(1/2 + n : ℝ)))
    fun σ => ?_).trans_eq (mul_assoc _ _ _).symm
  refine (P.comps_partial (G.error_lift t.2) j x ϑ _).trans ((hC σ (t,ϑ) x ?_).trans ?_)
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun σ => |ρ σ|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)).trans hx)
  · exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun σ _ => h₀ σ) (Finset.mem_univ σ))
      (weight_rpow_pos x _).le

/-- The phase error has order `1/2`. -/
theorem Exterior.error : Symbol (G.box P.toWindow) (1/2) (G.errorA P) := by
  have hc : Family P.toWindow (1/2) Slots (fun j (t : Icc 0 S) => P.comps (G.error t) j)
      P.stepL := by
    refine ⟨fun j t x θ hθ => P.comps_smooth (G.error_lift t.2) j x hθ,P.stepL_smooth,
      fun j t x θ hθ i => P.comps_step (G.error_lift t.2) j x hθ i,fun j n => ?_⟩
    exact error_decay P h j n
  refine ⟨G.errorA_smooth P,order_of_far isCompact_Icc (uniqueDiffOn_Icc G.pos)
    (G.errorA_smooth P) fun m => ?_⟩
  obtain ⟨C,ρ,h₀,hC⟩ := hc.far m 0
  let a : Fin 0 → Fin 2 := Fin.elim0
  let L : Slots 0 →L[ℝ] ℝ := ContinuousLinearMap.proj a
  have he (t : ℝ) : (fun q : Space × X => G.errorA P (t,q)) =
      fun q => L (P.comps (G.error t) 0 q) := by
    funext q
    exact (angular_zero (fun θ => G.error t (q.1,θ)) (P.ang q.2) fun k => P.e (a k) q.2).symm
  refine ⟨‖L‖ * C,ρ,by positivity,fun t x hx θ hθ => ?_⟩
  have h₁ := Order.zoomed (u := fun (t : Icc 0 S) => P.comps (G.error t) 0)
    (hc.smooth 0) t x (P.subset hθ)
  rw [he,mul_assoc]
  exact (jet_post L h₁ m).trans (mul_le_mul_of_nonneg_left (hC t x hx θ hθ) (norm_nonneg _))

end Geometry
end Curvature.Optical.MassiveShear
