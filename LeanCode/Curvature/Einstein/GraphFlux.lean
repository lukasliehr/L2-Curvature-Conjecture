import Curvature.Einstein.GraphFlux.Current

/-!
# Flux through a time graph

Lemma 27.43. Integrating a spatial partial of each component primitive
gives zero. The moving boundary terms sum to the differential of the
graph applied to the original vector flux.

See `st:fm029-4:graph-flux`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.GraphFlux
open Sobolev (axis)

variable {ℓ b : ℝ} {f : Space → ℝ} {O : Set Domain} {e : Domain → ℝ} {p : Domain → Space}

def boundaryTerm (ℓ : ℝ) (f : Space → ℝ) (p : Domain → Space) (i : Fin 3) (x : Space) :=
  fderiv ℝ f x (axis i) * p (f x,x) i + primitive ℓ f (space p i) x

namespace Current
variable (h : Current ℓ b O e p) (hf : ContDiff ℝ 1 f) (ht : ∀ x, f x ∈ Ioo ℓ b)
include h ht

theorem primitive_divergence (x : Space) :
    primitive ℓ f (divergence e p) x =
      flux f e p x - e (ℓ,x) + ∑ i, boundaryTerm ℓ f p i x := by
  have hx := ht x
  have hm : MapsTo (fun t => (t,x)) (Icc ℓ (f x)) O :=
    fun t h' => h.mem (Icc_subset_Icc_right hx.2.le h') x
  have hc : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
  obtain ⟨hi,he⟩ := HarmonicBackground.interval_continuous hx.1.le
    (h.scalar.continuousOn.comp hc.continuousOn hm)
    (fun s hs => h.time_derivative (Icc_subset_Icc_right hx.2.le (Ioo_subset_Icc_self hs)) x)
    (h.time_continuous.comp hc.continuousOn hm)
  have hj (i : Fin 3) : IntervalIntegrable (fun t => space p i (t,x)) volume ℓ (f x) :=
    ((h.space_continuous i).comp hc.continuousOn hm).intervalIntegrable_of_Icc hx.1.le
  have hd : (∑ i, fderiv ℝ f x (axis i) * p (f x,x) i) = fderiv ℝ f x (p (f x,x)) := by
    conv_rhs => rw [← Sobolev.sum_coord_axis (p (f x,x)),map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  unfold primitive divergence flux boundaryTerm
  have hu : IntervalIntegrable (fun t => ∑ i, space p i (t,x)) volume ℓ (f x) := by
    have hz : (fun t => ∑ i, space p i (t,x)) = ∑ i, fun t => space p i (t,x) := by
      funext t
      rw [Finset.sum_apply]
    rw [hz]
    exact IntervalIntegrable.sum _ (fun i _ => hj i)
  rw [intervalIntegral.integral_add hi hu,he,
    intervalIntegral.integral_finsetSum (f := fun i t => space p i (t,x)) (fun i _ => hj i),
    Finset.sum_add_distrib,hd]
  simp only [primitive,Function.comp_apply]
  ring

variable {K : Set Space} (hk : IsCompact K)
    (hs : ∀ t ∈ Icc ℓ b, ∀ x ∉ K, e (t,x) = 0 ∧ p (t,x) = 0)
include hf hk hs

theorem boundary_integral (i : Fin 3) :
    Integrable (boundaryTerm ℓ f p i) ∧ (∫ x, boundaryTerm ℓ f p i x) = 0 := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have hv : ContDiffOn ℝ 1 (fun z => p z i) O := L.contDiff.comp_contDiffOn h.vector
  refine Wave.integral_compact_partial i
    (g := primitive ℓ f (fun z => p z i)) ?_ ?_ ?_
  · apply HasCompactSupport.of_support_subset_isCompact hk
    intro x hx
    by_contra hn
    apply hx
    unfold primitive
    have H : (∫ t in ℓ..f x, p (t,x) i) = ∫ _ in ℓ..f x, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht'
      rw [uIcc_of_le (ht x).1.le] at ht'
      change p (t,x) i = 0
      rw [(hs _ (Icc_subset_Icc_right (ht x).2.le ht') x hn).2]
      rfl
    simpa using H
  · have hc : Continuous (fun x => p (f x,x)) :=
      h.vector.continuousOn.comp_continuous (hf.continuous.prodMk continuous_id)
        (fun x => h.mem (Ioo_subset_Icc_self (ht x)) x)
    exact (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (L.continuous.comp hc)).add (primitive_continuous hf.continuous ht
        ((h.space_continuous i).mono h.contains))
  · intro x
    have hh := primitive_line hf ht h.openSet h.contains hv x (axis i)
    have he : primitive ℓ f (fun z => fderiv ℝ (fun y => p y i) z (0,axis i)) x =
        primitive ℓ f (space p i) x := by
      apply intervalIntegral.integral_congr
      intro t ht'
      rw [uIcc_of_le (ht x).1.le] at ht'
      exact h.component_deriv i (h.mem (Icc_subset_Icc_right (ht x).2.le ht') x)
    rw [he] at hh
    exact hh

theorem flux_integrable : Integrable (flux f e p) := by
  apply (h.flux_continuous hf ht).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro x hx
  by_contra hn
  obtain ⟨he,hp⟩ := hs (f x) (Ioo_subset_Icc_self (ht x)) x hn
  exact hx (by simp [flux,he,hp])

omit hf ht in
theorem initial_integrable : Integrable (fun x => e (ℓ,x)) := by
  have hc : Continuous (fun x => e (ℓ,x)) :=
    h.scalar.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => h.mem (left_mem_Icc.mpr h.lt.le) x)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hk
  intro x hx
  by_contra hn
  exact hx (hs _ (left_mem_Icc.mpr h.lt.le) x hn).1

theorem graph_flux :
    Integrable (primitive ℓ f (divergence e p)) ∧
    (∫ x, flux f e p x - e (ℓ,x)) = ∫ x, ∫ t in ℓ..f x, divergence e p (t,x) := by
  have hi : Integrable (fun x => flux f e p x - e (ℓ,x)) := (h.flux_integrable hf ht hk hs).sub (h.initial_integrable hk hs)
  have hj := fun i => h.boundary_integral hf ht hk hs i
  have hu := integrable_finsetSum (s := Finset.univ) (fun i _ => (hj i).1)
  have he : primitive ℓ f (divergence e p) =
      fun x => flux f e p x - e (ℓ,x) + ∑ i, boundaryTerm ℓ f p i x :=
    funext (h.primitive_divergence ht)
  change _ ∧ _ = ∫ x, primitive ℓ f (divergence e p) x
  rw [he]
  dsimp only
  rw [integral_add hi hu,integral_finsetSum _ (fun i _ => (hj i).1),
    Finset.sum_eq_zero (fun i _ => (hj i).2),add_zero]
  exact ⟨hi.add hu,rfl⟩

end Current
end Curvature.Einstein.GraphFlux
