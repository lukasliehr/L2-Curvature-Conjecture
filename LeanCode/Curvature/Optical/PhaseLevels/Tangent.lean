import Curvature.Optical.NormalData.Levels
import Curvature.Optical.RayVariation.Chart

/-!
# The tangent space of a phase level

For `st:fd031-1:phase-levels`. The one-sided differential of the phase in time and space is
defined at every point of the slab, including the caps. In a boundary chart every tangent vector
is the velocity of a curve which stays in the level for a time set with unique derivatives, so
the tangent space of any chart is the kernel of this differential.
-/

open Filter Set
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalData
open Angular (Sphere Space)
open Slab (side)

/-- Two hyperplanes, one contained in the other. -/
theorem ker_eq_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E →ₗ[ℝ] ℝ}
    (h : LinearMap.ker f ≤ LinearMap.ker g) (hg : g ≠ 0) : LinearMap.ker f = LinearMap.ker g := by
  obtain ⟨p,hp⟩ := DFunLike.ne_iff.mp hg
  have hf : f p ≠ 0 := fun h' => hp (h h')
  refine le_antisymm h fun x hx => ?_
  have hy : g (x - (f x / f p) • p) = 0 := h (by
    rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hf,sub_self])
  rw [map_sub,map_smul,LinearMap.mem_ker.mp hx,zero_sub,neg_eq_zero,smul_eq_mul] at hy
  rcases mul_eq_zero.mp hy with h' | h'
  · exact (div_eq_zero_iff.mp h').resolve_right hf
  · exact absurd h' hp

/-- The parameters which keep a line in a time interval have unique derivatives at zero. -/
theorem line_times {I : Set ℝ} (hc : I.OrdConnected) (hn : I.Nontrivial) {a b : ℝ} (ha : a ∈ I) :
    UniqueDiffWithinAt ℝ {r : ℝ | a + r * b ∈ I} 0 := by
  have hz₀ : (0:ℝ) ∈ {r : ℝ | a + r * b ∈ I} := by simpa using ha
  refine Time.uniqueDiff ⟨fun c hc' d hd r hr => ?_⟩ ?_ 0 hz₀
  · rcases le_total 0 b with h | h
    · exact hc.out hc' hd ⟨by nlinarith only [mul_le_mul_of_nonneg_right hr.1 h],
        by nlinarith only [mul_le_mul_of_nonneg_right hr.2 h]⟩
    · exact hc.out hd hc' ⟨by nlinarith only [mul_le_mul_of_nonpos_right hr.2 h],
        by nlinarith only [mul_le_mul_of_nonpos_right hr.1 h]⟩
  · rcases eq_or_ne b 0 with h | h
    · exact ⟨0,hz₀,1,by simpa [h] using ha,zero_ne_one⟩
    · obtain ⟨c,hc',hne⟩ := hn.exists_ne a
      refine ⟨0,hz₀,(c - a) / b,?_,(div_ne_zero (sub_ne_zero.mpr hne) h).symm⟩
      rw [mem_setOf_eq,div_mul_cancel₀ _ h,add_sub_cancel]
      exact hc'

section Curves
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : OpenPartialHomeomorph E (ℝ × F)} {z : E} {I : Set ℝ} {S : Set E}
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {l : F →L[ℝ] ℝ} {s : ℝ}

/-- A tangent vector of a flat hypersurface is the velocity of a curve in it over a time set
with unique derivatives. -/
theorem curve_tangent (hz : z ∈ e.source) (hs : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (hc : I.OrdConnected) (hn : I.Nontrivial)
    (hzI : (e z).1 ∈ I) (hzs : l (e z).2 = s)
    (hS : ∀ p ∈ e.source, (e p).1 ∈ I → l (e p).2 = s → p ∈ S ∧ f p = s)
    (hf : HasFDerivWithinAt f f' S z) {ξ : E} (hξ : fderiv ℝ (fun p => l (e p).2) z ξ = 0) :
    f' ξ = 0 := by
  have hd : HasFDerivAt e (fderiv ℝ e z) z :=
    ((hs.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt e.symm (fderiv ℝ e.symm (e z)) (e z) :=
    ((hi.contDiffAt (e.open_target.mem_nhds (e.map_source hz))).differentiableAt
      (by simp)).hasFDerivAt
  have hinv : fderiv ℝ e.symm (e z) (fderiv ℝ e z ξ) = ξ := by
    have h : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq (e.eventually_left_inverse hz)
    exact DFunLike.congr_fun ((hd'.comp z hd).unique h) ξ
  have h₀ : l (fderiv ℝ e z ξ).2 = 0 := by
    have h : HasFDerivAt (fun p => l (e p).2)
        ((l.comp (ContinuousLinearMap.snd ℝ ℝ F)).comp (fderiv ℝ e z)) z :=
      (l.comp (ContinuousLinearMap.snd ℝ ℝ F)).hasFDerivAt.comp z hd
    rw [h.fderiv] at hξ
    exact hξ
  let c : ℝ → ℝ × F := fun r => e z + r • fderiv ℝ e z ξ
  have hc' : HasDerivAt c (fderiv ℝ e z ξ) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ e z ξ)).const_add (e z)
  have hc₀ : c 0 = e z := by simp [c]
  have hm : c ⁻¹' e.target ∈ 𝓝 (0:ℝ) := by
    refine hc'.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
    rw [hc₀]
    exact e.map_source hz
  let R := {r : ℝ | (e z).1 + r * (fderiv ℝ e z ξ).1 ∈ I} ∩ c ⁻¹' e.target
  have hR : UniqueDiffWithinAt ℝ R 0 := (line_times hc hn hzI).inter hm
  have hmem : ∀ r ∈ R, e.symm (c r) ∈ S ∧ f (e.symm (c r)) = s := by
    intro r hr
    refine hS _ (e.map_target hr.2) ?_ ?_
    · rw [e.right_inv hr.2]
      exact hr.1
    · rw [e.right_inv hr.2]
      change l ((e z).2 + r • (fderiv ℝ e z ξ).2) = s
      rw [map_add,map_smul,h₀,smul_zero,add_zero,hzs]
  have hz₀ : z = e.symm (c 0) := by rw [hc₀,e.left_inv hz]
  have hcurve : HasDerivAt (fun r => e.symm (c r)) ξ 0 := by
    have h := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hd' hc' hc₀.symm
    rw [hinv] at h
    exact h
  have h₁ : HasDerivWithinAt (fun r => f (e.symm (c r))) (f' ξ) R 0 :=
    hf.comp_hasDerivWithinAt_of_eq (0:ℝ) hcurve.hasDerivWithinAt (fun r hr => (hmem r hr).1) hz₀
  have h₂ : HasDerivWithinAt (fun r => f (e.symm (c r))) 0 R 0 := by
    refine (hasDerivWithinAt_const (0:ℝ) R s).congr (fun r hr => (hmem r hr).2) ?_
    rw [← hz₀]
    refine (hS z hz hzI hzs).2
  exact hR.eq_deriv _ h₁ h₂

/-- The two parts of a differential on a slab. -/
theorem slab_parts {f : ℝ × E → ℝ} {L : ℝ × E →L[ℝ] ℝ} {t c : ℝ} {x : E}
    (hI : UniqueDiffWithinAt ℝ I t) (ht : t ∈ I) (h : HasFDerivWithinAt f L (side I E) (t,x))
    (hc : HasDerivWithinAt (fun r => f (r,x)) c I t) (y : ℝ × E) :
    L y = y.1 * c + fderiv ℝ (fun v => f (t,v)) x y.2 := by
  have h₁ : HasDerivWithinAt (fun r => f (r,x)) (L (1,0)) I t :=
    h.comp_hasDerivWithinAt t (((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt)
      (fun r hr => (⟨hr,mem_univ _⟩ : (r,x) ∈ side I E))
  have h₂ : HasFDerivAt (fun v => f (t,v)) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    hasFDerivWithinAt_univ.mp (h.comp (s := univ) x
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
      (fun v _ => (⟨ht,mem_univ _⟩ : (t,v) ∈ side I E)))
  rw [h₂.fderiv,hI.eq_deriv _ hc h₁,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply,← smul_eq_mul,← map_smul,← map_add]
  congr 1
  exact Prod.ext (by simp) (by simp)

end Curves

variable {B : NormalBounds} {D : NormalData B} {σ : Sign} {I : Set ℝ} {u : Family} {w : Sphere}
    {s t : ℝ} {z : Event}

/-- The one-sided differential of a phase in time and space, at a fixed angle. -/
def differential (I : Set ℝ) (u : Family) (w : Sphere) (z : Event) : Event →L[ℝ] ℝ :=
  fderivWithin ℝ (fun p : Event => u (p.1,p.2,w)) (side I Space) z

theorem Phase.differential_at (hu : D.Phase σ I u) (w : Sphere) (hz : z.1 ∈ I) :
    HasFDerivWithinAt (fun p : Event => u (p.1,p.2,w)) (differential I u w z) (side I Space) z :=
  (((fixed_angle hu.smooth w).smooth z ⟨hz,mem_univ _⟩).differentiableWithinAt
    (by simp)).hasFDerivWithinAt

/-- The two parts of the differential are the right side of the phase equation and `D_xu`. -/
theorem Phase.differential_apply (hu : D.Phase σ I u) (ht : t ∈ I) (x : Space) (w : Sphere)
    (y : Event) : differential I u w (t,x) y =
      y.1 * D.H σ t x (momentum u t x w) + Dx (slice u t) w x y.2 :=
  slab_parts (hu.window.unique t ht) ht (hu.differential_at (z := (t,x)) w ht)
    (hu.equation t ht x w) y

/-- The scalar coordinate of the phase space as a continuous linear function. -/
def scalarPart (w : Sphere) : PhaseSpace w →L[ℝ] ℝ :=
  WithLp.fstL 2 ℝ ℝ (Angular.planeAt w →L[ℝ] ℝ)

theorem scalarPart_apply (y : PhaseSpace w) : scalarPart w y = y.fst := rfl

theorem LevelChart.tangent_le (e : LevelChart I u w s z) (hc : I.OrdConnected)
    (hn : I.Nontrivial) (hz : z ∈ level I u w s)
    (hd : HasFDerivWithinAt (fun p : Event => u (p.1,p.2,w)) (differential I u w z)
      (side I Space) z) {ξ : Event} (hξ : ξ ∈ e.tangent) : differential I u w z ξ = 0 := by
  obtain ⟨hy,hs⟩ := (e.product z e.mem).mp hz
  have hS : ∀ p ∈ e.chart.source, (e.chart p).1 ∈ I → scalarPart w (e.chart p).2 = s →
      p ∈ side I Space ∧ u (p.1,p.2,w) = s := by
    intro p hp h₁ h₂
    obtain ⟨h₃,h₄⟩ := (e.product p hp).mpr ⟨h₁,h₂⟩
    exact ⟨⟨h₃,mem_univ _⟩,h₄⟩
  have hξ' : fderiv ℝ (fun p => scalarPart w (e.chart p).2) z ξ = 0 := hξ
  exact curve_tangent (E := Event) (F := PhaseSpace w) (e := e.chart) (l := scalarPart w) (ξ := ξ)
    e.mem e.smooth e.inverse hc hn hy hs hS hd hξ'

/-- The tangent space of a level does not depend on the boundary chart. -/
theorem LevelChart.tangent_eq (e : LevelChart I u w s z) (hc : I.OrdConnected)
    (hn : I.Nontrivial) (hz : z ∈ level I u w s)
    (hd : HasFDerivWithinAt (fun p : Event => u (p.1,p.2,w)) (differential I u w z)
      (side I Space) z) (h₀ : differential I u w z ≠ 0) :
    e.tangent = LinearMap.ker (differential I u w z).toLinearMap :=
  ker_eq_of_le (fun _ hξ => e.tangent_le hc hn hz hd hξ) fun h =>
    h₀ (ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x)

end Curvature.Optical.NormalData
