import Curvature.Harmonic.WeakBounds
import Curvature.Harmonic.Interpolation

/-!
# Local integrability of the weak harmonic equations

The full matrix is measured in the Frobenius norm. Each derivative
entry has a local L⁶ bound, and all test equations are independent of
the chosen representatives. See `st:harmonic-a:weak-ricci-flat`.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates
open Weighted (LocalL2 vol)

variable {Ω : Region₃} {Λ : ℝ} {g : X 3 → Mat 3} {H : X 3 → Jet 3}
    {K : X 3 → Fin 3 → Jet 3} {S : Set (X 3)}

theorem Comparable.continuous_inverse (h : Comparable Ω Λ g) :
    ContinuousOn (fun x => (g x)⁻¹) Ω := by
  intro x hx
  have hu : IsUnit (g x) :=
    (g x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (h.positive x hx).det_pos.ne')
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  have hh : ContinuousAt Ring.inverse (g x) :=
    (contDiffAt_ringInverse (𝕜 := ℝ) (n := 1) hu.unit).continuousAt
  exact hh.comp_continuousWithinAt (h.continuous x hx)

theorem OrderedJets.local_six (h : OrderedJets Ω g H K) (i j k : Fin 3)
    (hs : IsCompact S) (ho : S ⊆ Ω) :
    MemLp (fun x => H x i j k) 6 (volume.restrict S) := by
  let u := fun x => H x i j k
  let v : X 3 → Sobolev.Gradient 3 ℝ := fun x => WithLp.toLp 2 fun a => K x a i j k
  have hu : LocalL2 Ω u := fun _ hU hc => ((h.first i) _ hU hc).continuousLinearMap_comp (coord j k)
  have hv : LocalL2 Ω v := fun _ hU hc => memLp_piLp_iff.mpr fun a =>
    ((h.second a i) _ hU hc).continuousLinearMap_comp (coord j k)
  have hw (a : Fin 3) : Sobolev.HasWeakDeriv volume Ω [axis a] u (fun x => v x a) :=
    ((h.weak₁ i).of_append ((h.weak₂ a i).perm (List.Perm.swap _ _ []))).postcomp (coord j k)
  choose r hr hsub using fun x : S => Metric.nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (ho x.property))
  have hl (x : S) : MemLp u 6 (volume.restrict (ball x.val (r x))) := by
    have hc := isCompact_closedBall x.val (r x)
    have h₀ : Sobolev.Ball.region x.val (r x) ≤ Ω := ball_subset_closedBall.trans (hsub x)
    have hm := Measure.restrict_mono_set (volume : Measure (X 3))
      (ball_subset_closedBall (x := x.val) (ε := r x))
    have hg : Sobolev.HasWeakGradient (Sobolev.Ball.region x.val (r x)) u v :=
      ⟨hu.locallyIntegrable.mono_set h₀,fun a => (hw a).restrict h₀⟩
    exact (Sobolev.Ball.first_order (hr x) ((hu _ (hsub x) hc).mono_measure hm)
      ((hv _ (hsub x) hc).mono_measure hm) hg).1.1
  obtain ⟨I,hi⟩ := hs.elim_finite_subcover (fun x : S => ball x.val (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  have hm := hu S ho hs
  apply (integrable_norm_rpow_iff hm.1 (by norm_num : (6:ℝ≥0∞) ≠ 0) (by simp)).mp
  exact IntegrableOn.mono_set (integrableOn_finset_iUnion.mpr
    (fun x _ => (integrable_norm_rpow_iff (hl x).1 (by norm_num) (by simp)).mpr (hl x))) hi

theorem Comparable.entry_top (h : Comparable Ω Λ g) (hs : IsCompact S) (ho : S ⊆ Ω)
    (a b : Fin 3) : MemLp (fun x => (g x)⁻¹ a b) ⊤ (volume.restrict S) := by
  have hI : ContinuousOn (fun x => (g x)⁻¹ a b) S :=
    (coord a b).continuous.comp_continuousOn (h.continuous_inverse.mono ho)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hI
  exact memLp_top_of_bound (hI.aestronglyMeasurable hs.measurableSet) B
    ((ae_restrict_mem hs.measurableSet).mono fun _ hx => hB _ hx)

theorem principal_mem (h : Comparable Ω Λ g) (w : OrderedJets Ω g H K)
    (hs : IsCompact S) (ho : S ⊆ Ω) (i j : Fin 3) :
    MemLp (fun x => principal (g x)⁻¹ (K x) i j) 2 (volume.restrict S) := by
  unfold principal
  refine memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ => ?_
  exact (((w.second a b) S ho hs).continuousLinearMap_comp (coord i j)).mul'
    (h.entry_top hs ho a b)

theorem gauge_six (h : Comparable Ω Λ g) (w : OrderedJets Ω g H K)
    (hs : IsCompact S) (ho : S ⊆ Ω) (j : Fin 3) :
    MemLp (fun x => contractionGauge (g x)⁻¹ (H x) j) 6 (volume.restrict S) := by
  unfold contractionGauge
  refine memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ => ?_
  exact ((w.local_six a b j hs ho).sub ((w.local_six j a b hs ho).const_mul (1/2:ℝ))).mul'
    (h.entry_top hs ho a b)

/-- A monomial with n first derivatives has reciprocal exponent n/6.
The case n = 0 represents bounded coefficients. -/
private def exponent (n : ℕ) : ℝ≥0∞ := ((n : ℝ≥0∞) * 6⁻¹)⁻¹

private theorem Bidegree.weak_mem (h : Comparable Ω Λ g) (w : OrderedJets Ω g H K)
    (hs : IsCompact S) (ho : S ⊆ Ω) {m n : ℕ} {f : Mat 3 → Jet 3 → ℝ} (hf : Bidegree m n f) :
    MemLp (fun x => f (g x)⁻¹ (H x)) (exponent n) (volume.restrict S) := by
  induction hf with
  | matrix i j => simpa [exponent] using h.entry_top hs ho i j
  | jet i j k => simpa [exponent] using w.local_six i j k hs ho
  | scale c _ ih => exact ih.const_mul c
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | sub _ _ h₁ h₂ => exact h₁.sub h₂
  | sum _ ih => exact memLp_finsetSum _ fun i _ => ih i
  | @mul m n r s f g _ _ h₁ h₂ =>
    haveI : ENNReal.HolderTriple (exponent n) (exponent s) (exponent (n+s)) :=
      ⟨by simp [exponent, add_mul]⟩
    exact h₂.mul' h₁

theorem quadratic_three (h : Comparable Ω Λ g) (w : OrderedJets Ω g H K)
    (hs : IsCompact S) (ho : S ⊆ Ω) (i j : Fin 3) :
    MemLp (fun x => Q (g x)⁻¹ (H x) i j) 3 (volume.restrict S) := by
  have he : exponent 2 = 3 := by
    apply ENNReal.toReal_eq_toReal_iff' (by simp [exponent]) (by simp) |>.mp
    norm_num [exponent]
  rw [← he]
  exact (Q_degree i j).weak_mem h w hs ho

theorem terms_mem (h : Comparable Ω Λ g) (w : OrderedJets Ω g H K)
    (hs : IsCompact S) (ho : S ⊆ Ω) (i j : Fin 3) :
    MemLp (fun x => contractionGauge (g x)⁻¹ (H x) j) 2 (volume.restrict S) ∧
    MemLp (fun x => principal (g x)⁻¹ (K x) i j) 2 (volume.restrict S) ∧
    MemLp (fun x => Q (g x)⁻¹ (H x) i j) 2 (volume.restrict S) := by
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  exact ⟨(gauge_six h w hs ho j).mono_exponent (by norm_num), principal_mem h w hs ho i j,
    (quadratic_three h w hs ho i j).mono_exponent (by norm_num)⟩

end Curvature.RicciCoordinates
