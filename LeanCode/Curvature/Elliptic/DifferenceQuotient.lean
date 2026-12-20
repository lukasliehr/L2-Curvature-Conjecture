import Curvature.Elliptic.DifferenceQuotient.Commutator
import Curvature.Extension.Ball.Density.Approximation.Norms
import Curvature.Sobolev.ComplexTests

/-!
# Interior H² on a plateau for a variable coefficient

Part 3, Lemma 11.30 (`st:cz-b:difference-quotient`). The quantitative
estimate uses the prescribed constant. Coefficient derivatives are
controlled on the compact neighbourhood. Ellipticity is only needed
on the support of the cutoff. The local statement on all of the open
set requires a separate exhaustion argument.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

namespace Curvature.Elliptic.DifferenceQuotient

open Sobolev Extension.Ball.Density

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {η : Domain d → ℝ}
    {Q : Coefficient d} {a b M δ : ℝ} {u f : Domain d → ℝ} {G : Domain d → Domain d}

/-- Ordered weak derivatives of the gradient give exactly the Cartesian
second-order Sobolev certificate. -/
theorem hessian_cartesian {V : Opens (Domain d)} (hs : V ≤ Ω)
    (hu : HasWeakGradient Ω u G)
    (hv : MemLp u 2 (volume.restrict (V : Set (Domain d))))
    (hg : MemLp G 2 (volume.restrict (V : Set (Domain d))))
    {H : Domain d → Gradient d (Domain d)}
    (hh : MemLp H 2 (volume.restrict (V : Set (Domain d)))) (hw : HasWeakGradient V G H) :
    OrderedData V 2 2 u G H ∧ ∃ U, CartesianData V 2 2 u U := by
  have hd : HasWeakGradient V u G :=
    ⟨hu.1.mono_set hs, fun i ↦ (hu.2 i).restrict hs⟩
  have ho : OrderedData V 2 2 u G H := by
    refine ⟨hv, hg, hh, fun _ ↦ hd, fun _ i j ↦ ?_⟩
    let L : Domain d →L[ℝ] ℝ := EuclideanSpace.proj j
    have h₁ := (hw.2 i).postcomp L
    exact ((hd.2 j).append h₁).perm (List.Perm.swap _ _ [])
  exact ⟨ho, ho.cartesian le_rfl (by norm_num)⟩

theorem constant_commutator (ρ : Mollifier (Domain d))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (Q : Coefficient d)
    (hA : MeasurableSet A) (hg : MemLp G 2 (volume.restrict A)) (n : ℕ) :
    commutator ρ hε A (fun _ ↦ Q) G n = 0 := by
  have hl := ((memLp_indicator_iff_restrict hA).mpr hg).locallyIntegrable (by norm_num)
  let L := euclideanOperator Q
  have he : applyField (fun _ ↦ Q) (regularize ρ hε A G n) =
      regularize ρ hε A (applyField (fun _ ↦ Q) G) n := by
    funext x
    have hi := ρ.integrable_convolution (hε n) hl x
    change L (∫ y, (ρ.dilate (hε n)).density (x-y) • A.indicator G y) = _
    rw [← L.integral_comp_comm hi]
    apply integral_congr_ae
    refine .of_forall fun y ↦ ?_
    dsimp only
    rw [map_smul]
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, map_zero]
  rw [commutator, he, sub_self]

/-- The ordered Hessian on the plateau and its quantitative L² estimate.
The constant is uniform in the clearance, the domain and the cutoff. -/
theorem variable_interior {q : Domain d → Coefficient d} {L : ℝ} (hK : IsCompact K) (hδ : 0 < δ)
    (hs : cthickening δ K ⊆ Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    (hd : ∀ z ∈ cthickening δ K, ∀ v, ‖fderiv ℝ q z v‖ ≤ L * ‖v‖) (hη : ContDiff ℝ ∞ η)
    (hb : Bounds q η K a b L M) (hw : HasWeakGradient Ω u G)
    (hu : MemLp u 2 (volume.restrict (cthickening δ K)))
    (hg : MemLp G 2 (volume.restrict (cthickening δ K)))
    (hf : MemLp f 2 (volume.restrict (cthickening δ K)))
    (h : WeakDivergence Ω (applyField q G) f) :
    ∃ H : Domain d → Gradient d (Domain d),
      OrderedData (plateau η) 2 2 u G H ∧
      (∃ U, CartesianData (plateau η) 2 2 u U) ∧
      size H (volume.restrict (plateau η : Set (Domain d))) ≤
        constant d a b * (size f (volume.restrict (cthickening δ K)) +
          (L+M)*size G (volume.restrict (cthickening δ K))) := by
  obtain ⟨ρ, hρ, -⟩ := exists_unit_mollifier (V := Domain d)
  let ε := fun n : ℕ ↦ δ * (1 / (((n+1 : ℕ) : ℝ) + 1))
  have hε (n) : 0 < ε n := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := by
    have h₀ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [ε, Function.comp_def, mul_zero] using h₀.const_mul δ
  have hr (n) : ε n * ρ.radius < δ := by
    rw [hρ, mul_one]
    apply mul_lt_of_lt_one_right hδ
    rw [div_lt_one (by positivity)]
    simp
    positivity
  have hA : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨H, hH, ht', hh⟩ := interior_of_commutator ρ hε hK hδ hs hq hη hb hw
    hg hf h ht hr (commutator_tendsto ρ hε hb.d_nonneg hK hA
      (fun _ hx => closedBall_subset_cthickening hx _ (mem_closedBall_self hδ.le)) hs hq hd hg ht
      (fun n _ hx => (closedBall_near (hr n) hx).self_of_nhds))
  have hk : (plateau η : Set (Domain d)) ⊆ cthickening δ K :=
    (plateau_subset hb.support).trans fun _ hx ↦
      closedBall_subset_cthickening hx _ (mem_closedBall_self hδ.le)
  have hm := Measure.restrict_mono_set (volume : Measure (Domain d)) hk
  obtain ⟨ho, hc⟩ := hessian_cartesian (V := plateau η) (hk.trans hs) hw (hu.mono_measure hm)
    (hg.mono_measure hm) hH ht'
  exact ⟨H, ho, hc, hh⟩

/-- Every compact plateau, every positive clearance, and the precise
constant of the lemma with coefficient derivative bound zero. -/
theorem constant_interior (hK : IsCompact K) (hδ : 0 < δ)
    (hs : cthickening δ K ⊆ Ω) (hη : ContDiff ℝ ∞ η)
    (hb : Bounds (fun _ ↦ Q) η K a b 0 M) (hw : HasWeakGradient Ω u G)
    (hu : MemLp u 2 (volume.restrict (cthickening δ K)))
    (hg : MemLp G 2 (volume.restrict (cthickening δ K)))
    (hf : MemLp f 2 (volume.restrict (cthickening δ K)))
    (h : WeakDivergence Ω (applyField (fun _ ↦ Q) G) f) :
    ∃ H : Domain d → Gradient d (Domain d),
      OrderedData (plateau η) 2 2 u G H ∧
      (∃ U, CartesianData (plateau η) 2 2 u U) ∧
      size H (volume.restrict (plateau η : Set (Domain d))) ≤
        constant d a b * (size f (volume.restrict (cthickening δ K)) +
          M*size G (volume.restrict (cthickening δ K))) := by
  simpa only [zero_add] using variable_interior hK hδ hs contDiffOn_const
    (by intros; simp) hη hb hw hu hg hf h

end Curvature.Elliptic.DifferenceQuotient
