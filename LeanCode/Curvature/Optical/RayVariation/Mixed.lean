import Curvature.Geometry.ChartChange
import Curvature.Optical.NormalRays.Momentum.Regular

/-!
# Time derivatives of label derivatives

For `st:fd031-1:ray-variation`. A family of solutions with labels in any normed space has one
smooth extension near each label, also at a cap. Symmetry of the second differential of this
extension exchanges the one-sided time derivative and the label derivative. The label space is
arbitrary, so the same equations hold for angular labels in a chart.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Space)
open Parabolic (spatialDeriv)
open Slab (side)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 550000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ} {t : ℝ} {x : E}

/-- The time derivative of the spatial differential is the spatial differential of the time
derivative, with one-sided time derivatives at the ends of the interval. -/
theorem Slab.Germ.deriv_spatial {f : ℝ × E → F} {V : E → F} (hf : Slab.Germ I f (t,x))
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t)
    (hV : ∀ᶠ y in 𝓝 x, HasDerivWithinAt (fun s => f (s,y)) (V y) I t) :
    HasDerivWithinAt (fun s => spatialDeriv f (s,x)) (fderiv ℝ V x) I t := by
  obtain ⟨U,g,ho,hz,hg,he⟩ := hf.open_extension
  let A := fderiv ℝ (fderiv ℝ g) (t,x)
  have hs : ContDiffAt ℝ ∞ g (t,x) := hg.contDiffAt (ho.mem_nhds hz)
  have hA : HasFDerivAt (fderiv ℝ g) A (t,x) :=
    ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hsym := (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (by simp)
  have hx := hasFDerivAt_prodMk_right (𝕜 := ℝ) t x
  have hV' : V =ᶠ[𝓝 x] fun y => fderiv ℝ g (t,y) (1,0) := by
    filter_upwards [hV,hx.continuousAt (ho.mem_nhds hz)] with y h₁ h₂
    have hd := ((hg.contDiffAt (ho.mem_nhds h₂)).differentiableAt (by simp)).hasFDerivAt
    have ha := (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
    refine hu.eq_deriv _ h₁
      ((hd.comp_hasDerivAt t ha).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ha.continuousAt (ho.mem_nhds h₂))] with r hr hr'
    exact (he ⟨⟨hr,mem_univ _⟩,hr'⟩).symm
  have hd : fderiv ℝ V x = (A (1,0)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hq : HasFDerivAt (fun y => fderiv ℝ g (t,y) (1,0)) _ x :=
      (Chart.hasFDerivAt_eval hA (1,0)).comp x hx
    rw [hV'.fderiv_eq,hq.fderiv]
    ext v
    exact hsym.eq (0,v) (1,0)
  have hr : HasDerivAt (fun s : ℝ => (s,x)) ((1:ℝ),(0:E)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hc : HasDerivAt (fun s => (fderiv ℝ g (s,x)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((A (1,0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) t := by
    simpa using (hA.comp_hasDerivAt t hr).clm_comp
      (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))
  rw [hd]
  refine hc.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hr.continuousAt (ho.mem_nhds hz))] with s hs hs'
  exact (Slab.spatial_extension ho hg he ⟨⟨hs,mem_univ _⟩,hs'⟩).symm

/-- Continuity in time of the spatial differential. -/
theorem Slab.Smooth.continuous_spatial {f : ℝ × E → F} (hf : Slab.Smooth I f) (x : E) :
    ContinuousOn (fun s => spatialDeriv f (s,x)) I := by
  have h : Slab.Smooth I (spatialDeriv f) := fun z hz => (hf z hz).spatial
  exact (h.time x).continuousOn

namespace NormalData

variable {B : NormalBounds} (D : NormalData B) (σ : Sign)

/-- The differential of a map on states in terms of the two partial differentials. -/
theorem state_fderiv {f : Space → Space → Space} {x p : Space}
    (hf : ContDiffAt ℝ ∞ (fun z : State => f z.1 z.2) (x,p)) (u v : Space) :
    fderiv ℝ (fun z : State => f z.1 z.2) (x,p) (u,v) =
      fderiv ℝ (fun y => f y p) x u + fderiv ℝ (f x) p v := by
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hd.comp x (f := fun y => (y,p)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)).fderiv
  have h₂ := (hd.comp p (f := fun y => (x,y)) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x p)).fderiv
  have h₁' := DFunLike.congr_fun h₁ u
  have h₂' := DFunLike.congr_fun h₂ v
  change fderiv ℝ (fun y => f y p) x u = fderiv ℝ (fun z : State => f z.1 z.2) (x,p) (u,0) at h₁'
  change fderiv ℝ (f x) p v = fderiv ℝ (fun z : State => f z.1 z.2) (x,p) (0,v) at h₂'
  rw [h₁',h₂',← map_add]
  simp

/-- The variational equations for the label derivatives of a smooth family of solutions of
the Hamilton equations, with labels in any normed space. -/
theorem label_variation {X Q : ℝ × E → Space} (ht : t ∈ Icc 0 B.L)
    (hX : Slab.Germ (Icc 0 B.L) X (t,x)) (hQ : Slab.Germ (Icc 0 B.L) Q (t,x))
    (hn : Q (t,x) ≠ 0)
    (h₁ : ∀ᶠ y in 𝓝 x, HasDerivWithinAt (fun s => X (s,y))
      (-D.Hp σ t (X (t,y)) (Q (t,y))) (Icc 0 B.L) t)
    (h₂ : ∀ᶠ y in 𝓝 x, HasDerivWithinAt (fun s => Q (s,y))
      (D.Hx σ t (X (t,y)) (Q (t,y))) (Icc 0 B.L) t) :
    HasDerivWithinAt (fun s => spatialDeriv X (s,x))
      (-(D.Hpx σ t (X (t,x)) (Q (t,x))).comp (spatialDeriv X (t,x)) -
        (D.Hpp σ t (X (t,x)) (Q (t,x))).comp (spatialDeriv Q (t,x))) (Icc 0 B.L) t ∧
    HasDerivWithinAt (fun s => spatialDeriv Q (s,x))
      ((D.Hxx σ t (X (t,x)) (Q (t,x))).comp (spatialDeriv X (t,x)) +
        (D.Hxp σ t (X (t,x)) (Q (t,x))).comp (spatialDeriv Q (t,x))) (Icc 0 B.L) t := by
  have hu := uniqueDiffOn_Icc B.time_pos t ht
  have hd : HasFDerivAt (fun y => (X (t,y),Q (t,y)))
      ((spatialDeriv X (t,x)).prod (spatialDeriv Q (t,x))) x :=
    ((Exterior.ScaledPhase.germ_spatial ht hX).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((Exterior.ScaledPhase.germ_spatial ht hQ).differentiableAt (by simp)).hasFDerivAt
  have hp := D.Hp_smooth σ ht (X (t,x)) hn
  have hx := D.Hx_smooth σ ht (X (t,x)) hn
  constructor
  · refine (hX.deriv_spatial ht hu h₁).congr_deriv ?_
    have he := (((hp.differentiableAt (by simp)).hasFDerivAt.comp x hd).neg).fderiv
    refine he.trans ?_
    ext1 v
    change -(fderiv ℝ (fun z : State => D.Hp σ t z.1 z.2) (X (t,x),Q (t,x))
      (spatialDeriv X (t,x) v,spatialDeriv Q (t,x) v)) = _
    rw [state_fderiv hp,neg_add]
    exact (sub_eq_add_neg _ _).symm
  · refine (hQ.deriv_spatial ht hu h₂).congr_deriv ?_
    have he := ((hx.differentiableAt (by simp)).hasFDerivAt.comp x hd).fderiv
    refine he.trans ?_
    ext1 v
    exact state_fderiv hx _ _

end NormalData
end Curvature.Optical
