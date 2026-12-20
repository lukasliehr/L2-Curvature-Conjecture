import Curvature.Geometry.MetricDefinitions.Normalizer
import Curvature.Geometry.MetricDefinitions.Core

/-!
# An orthonormal frame normal at one point

Lemma 75.7 (`st:fm109-2:frames`), first assertion. The affine trial
fields have covariant derivative zero at the centre, so their Gram
form is stationary there. A smooth normalizer evaluated on this
stationary family preserves the first derivative of the trial fields.
-/

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Form E} {U : Set E} {p : E}

private def trial (g : E → Form E) (p y : E) : Lin E E :=
  ContinuousLinearMap.id ℝ E - christoffel g p (y - p)

private theorem trial_smooth (g : E → Form E) (p : E) : ContDiff ℝ ∞ (trial g p) :=
  contDiff_const.sub ((christoffel g p).contDiff.comp (contDiff_id.sub contDiff_const))

@[simp] private theorem trial_self (g : E → Form E) (p : E) :
    trial g p p = ContinuousLinearMap.id ℝ E := by simp [trial]

private theorem trial_deriv (g : E → Form E) (p : E) :
    HasFDerivAt (trial g p) (-(christoffel g p)) p := by
  have h := (christoffel g p).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p)
  simpa only [ContinuousLinearMap.comp_id] using!
    h.const_sub (ContinuousLinearMap.id ℝ E)

private theorem trial_column (g : E → Form E) (p u v : E) :
    fderiv ℝ (fun y => trial g p y v) p u = -christoffel g p u v := by
  have h := ((trial_deriv g p).clm_apply (hasFDerivAt_const v p)).fderiv
  rw [h]
  simp

/-- The pullback of the metric along the trial frame. -/
private def trialMetric (g : E → Form E) (p y : E) : Form E :=
  ((g y).comp (trial g p y)).flip.comp (trial g p y) |>.flip

private theorem trialMetric_apply (g : E → Form E) (p y v w : E) :
    trialMetric g p y v w = g y (trial g p y v) (trial g p y w) := rfl

@[simp] private theorem trialMetric_self (g : E → Form E) (p : E) :
    trialMetric g p p = g p := by
  ext u v
  rw [trialMetric_apply, trial_self]
  rfl

private theorem trialMetric_smooth (hg : IsMetricOn g U) (p : E) :
    ContDiffOn ℝ ∞ (trialMetric g p) U := by
  let L : Lin (Form E) (Form E) := flipOp (E := E) (F := ℝ)
  have ht := (trial_smooth g p).contDiffOn (s := U)
  exact L.contDiff.comp_contDiffOn
    ((L.contDiff.comp_contDiffOn (hg.smooth.clm_comp ht)).clm_comp ht)

private theorem trialMetric_deriv (hg : IsMetricOn g U) (hp : p ∈ U) :
    fderiv ℝ (trialMetric g p) p = 0 := by
  have h := ((trialMetric_smooth hg p).contDiffAt (hg.isOpen.mem_nhds hp)).differentiableAt
    (by simp)
  have ht (w : E) := (trial_deriv g p).clm_apply (hasFDerivAt_const w p)
  ext u v w
  have he : fderiv ℝ (fun y => trialMetric g p y v w) p u = 0 := by
    change fderiv ℝ (fun y => g y (trial g p y v) (trial g p y w)) p u = 0
    rw [hg.vector_compatible hp u (ht v).differentiableAt (ht w).differentiableAt]
    simp only [trial_column, trial_self, ContinuousLinearMap.id_apply, neg_add_cancel,
      map_zero, zero_apply, add_zero]
  rw [((h.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).clm_apply
    (hasFDerivAt_const w p)).fderiv] at he
  simpa using he

variable [FiniteDimensional ℝ E]

/-- A smooth family of isometries from the central fibre, with covariant
derivative zero there. This works for all nondegenerate signatures. -/
theorem IsMetricOn.local_normalizer (hg : IsMetricOn g U) (hp : p ∈ U) :
    ∃ (W : Set E) (P : E → Lin E E), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ P W ∧ P p = ContinuousLinearMap.id ℝ E ∧
      (∀ y ∈ W, ∀ u v, g y (P y u) (P y v) = g p u v) ∧
      ∀ u v, fderiv ℝ (fun y => P y v) p u + christoffel g p u (P p v) = 0 := by
  obtain ⟨O, N, ho, hpO, hN, hN₀, hnorm⟩ :=
    Form.smooth_normalizer (hg.invertible p hp) (hg.symm p hp)
  let H := trialMetric g p
  let W := U ∩ H ⁻¹' O
  let K := N ∘ H
  have hH : ContDiffOn ℝ ∞ H U := trialMetric_smooth hg p
  have hw : IsOpen W := hH.continuousOn.isOpen_inter_preimage hg.isOpen ho
  have hp' : p ∈ W := ⟨hp, by simpa [H] using hpO⟩
  have hK : ContDiffOn ℝ ∞ K W := hN.comp (hH.mono inter_subset_left) inter_subset_right
  have hk : K p = ContinuousLinearMap.id ℝ E := by simp [K, H, hN₀]
  have hK' : HasFDerivAt K (0 : Lin E (Lin E E)) p := by
    have h₁ := (hN.contDiffAt (ho.mem_nhds (show H p ∈ O from hp'.2))).differentiableAt
      (by simp)
    have h₂ := (hH.contDiffAt (hg.isOpen.mem_nhds hp)).differentiableAt (by simp)
    have hd := h₁.hasFDerivAt.comp p h₂.hasFDerivAt
    have he : fderiv ℝ H p = 0 := trialMetric_deriv hg hp
    rw [he, ContinuousLinearMap.comp_zero] at hd
    exact hd
  refine ⟨W, fun y => (trial g p y).comp (K y), hw, hp', inter_subset_left,
    (trial_smooth g p).contDiffOn.clm_comp hK, by simp [hk], ?_, ?_⟩
  · intro y hy u v
    exact hnorm (H y) hy.2 (fun u v => hg.symm y hy.1 _ _) u v
  · intro u v
    have hd := (trial_deriv g p).clm_apply (hK'.clm_apply (hasFDerivAt_const v p))
    change fderiv ℝ (fun y => trial g p y (K y v)) p u +
      christoffel g p u (trial g p p (K p v)) = 0
    rw [hd.fderiv]
    simp [hk]

/-- **Lemma 75.7** (`st:fm109-2:frames`), normal frame in an interior
chart. Every basis at the centre orthonormal for that metric is allowed. -/
theorem IsMetricOn.normal_frame {ι : Type*} [DecidableEq ι] {b : Basis ι ℝ E}
    (hg : IsMetricOn g U) (hp : p ∈ U) (hb : Observer.OrthoFrame (g p).toBilinForm b) :
    ∃ (W : Set E) (e : ι → E → E), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      (∀ i, ContDiffOn ℝ ∞ (e i) W ∧ e i p = b i) ∧
      (∀ y ∈ W, ∃ c : Basis ι ℝ E, (∀ i, c i = e i y) ∧ Observer.OrthoFrame (g y).toBilinForm c) ∧
      ∀ i u, fderiv ℝ (e i) p u + christoffel g p u (e i p) = 0 := by
  obtain ⟨W, P, ho, hp', hs, hd, he, hi, hΓ⟩ := hg.local_normalizer hp
  refine ⟨W, fun i y => P y (b i), ho, hp', hs,
    fun i => ⟨hd.clm_apply contDiffOn_const, by simp [he]⟩, ?_, fun i u => hΓ u (b i)⟩
  intro y hy
  have hP : Function.Injective (P y) := by
    intro u v huv
    apply (hg.invertible p hp).injective
    ext z
    rw [← hi y hy, ← hi y hy, huv]
  let L := LinearEquiv.ofInjectiveEndo (P y).toLinearMap hP
  exact ⟨b.map L, fun _ => rfl, fun i j => (hi y hy _ _).trans (hb i j)⟩

end Curvature.Chart
