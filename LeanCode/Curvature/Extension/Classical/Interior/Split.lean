import Curvature.Extension.Classical.Interior.System
import Curvature.Extension.Classical.Interior.Kernels.FarField
import Curvature.Extension.Classical.Interior.Kernels.Near
import Curvature.Extension.Classical.Interior.Commutator
import Curvature.Extension.Classical.Interior.JetIdentity

/-!
# Decomposing a localized derivative into the principal and error terms

For each derivative order the principal convolution has exactly the same
operator bound. The remaining near term is a cutoff commutator. A third
term is estimated using the separation of the two cutoff supports.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

def nearConstant : ℝ := kernel_near.choose

theorem near_ge_one : 1 ≤ nearConstant := kernel_near.choose_spec.1

theorem near_nonneg : 0 ≤ nearConstant := zero_le_one.trans near_ge_one

theorem near_bound (w : Radial.Dir → X → SourceValue) (E : ℝ)
    (hw : ∀ a, ContDiff ℝ ∞ (w a)) (ht : ∀ a, tsupport (w a) ⊆ (shellG : Set X))
    (he : ∀ a, lpNorm (w a) 2 volume ≤ E) :
    Extends (closure (shellD : Set X)) (shellConvolve w) (nearConstant * E) :=
  kernel_near.choose_spec.2 w E hw ht he

variable {χ : Radial.Transition} {R E : ℝ} {u : X → SourceValue} {v : X → CorrectionValue}
    {η μ : X → ℝ} {S : Set X} {m : ℕ}

theorem complement_smooth (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (1-η) :=
  contDiff_const.sub hη

theorem complement_range (hr : ∀ x, η x ∈ Icc (0:ℝ) 1) (x : X) :
    (1-η) x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (hr x).2,sub_le_self _ (hr x).1⟩

theorem localized_separation {c b : ℝ}
    (hs : ∀ x ∈ tsupport μ, ∀ y, η y ≠ 1 → c*b ≤ ‖x-y‖) :
    ∀ x ∈ tsupport μ, ∀ a y, localized χ R u (1-η) a y ≠ 0 → c*b ≤ ‖x-y‖ := by
  intro x hx a y hy
  exact hs x hx y (by intro h; apply hy; simp [localized,h])

theorem System.split_jet (h : System χ R E u v) (σ : Fin m → X)
    (hη : ContDiff ℝ ∞ η) (hr : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (ht : tsupport η ⊆ (shellG : Set X))
    (hμ : ContDiff ℝ ∞ μ) (hp : ∀ᶠ x in 𝓝ˢ S, μ x = 1)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hs : ∀ x ∈ tsupport μ, ∀ y, η y ≠ 1 → c*b ≤ ‖x-y‖) :
    jet σ v =ᶠ[𝓝ˢ S]
      shellConvolve (fun a => jet σ (localized χ R u η a)) +
        jet σ (shellConvolve (localized χ R u (1-η))) := by
  let U := interior {x | μ x = 1}
  have hU : U ∈ 𝓝ˢ S := by
    refine mem_nhdsSet_iff_forall.mpr fun x hx => isOpen_interior.mem_nhds ?_
    exact mem_interior_iff_mem_nhds.mpr (hp.filter_mono (nhds_le_nhdsSet hx))
  have hU' : ∀ᶠ x in 𝓝ˢ U, μ x = 1 := by
    refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    exact mem_interior_iff_mem_nhds.mp hx
  have hn := localized_smooth χ R h.source hη
  have hn' := localized_support χ R u ht
  have hnear := kernel_local_smooth _ hn hn'
  have hfar := kernel_far_smooth _ μ U hc hb (localized_smooth χ R h.source (complement_smooth hη))
    (h.localized_integrable (complement_smooth hη) (complement_range hr))
    hμ hU' (localized_separation hs)
  have he : v =ᶠ[𝓝ˢ S] shellConvolve (localized χ R u η) +
      shellConvolve (localized χ R u (1-η)) := by
    have hh := Measure.eqOn_open_of_ae_eq (U := U) (ae_restrict_of_ae (h.split hη hr))
      isOpen_interior h.correction.continuous.continuousOn
      (hnear.continuous.continuousOn.add
        (fun x hx => (hfar x hx).continuousAt.continuousWithinAt))
    exact mem_of_superset hU fun _ hx => hh hx
  rw [← kernel_local_derivative _ hn hn']
  filter_upwards [jet_congr he σ,hU] with x hx hx'
  rw [hx,jet,iteratedFDeriv_add_apply
    (hnear.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).contDiffAt
    ((hfar x hx').of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))]
  rfl

theorem localized_near (h : System χ R E u v)
    (hη : ContDiff ℝ ∞ η) (hr : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (ht : tsupport η ⊆ (shellG : Set X)) :
    Extends (closure (shellD : Set X)) (shellConvolve (localized χ R u η)) (nearConstant * E) :=
  near_bound _ _ (localized_smooth χ R h.source hη) (localized_support _ _ _ ht)
    fun a => (localized_l2 χ R (memLp_G h.source.continuous) shellG.isOpen.measurableSet
      ht hr a).trans (h.source_bound (Subset.refl _))

theorem split_near (H : Shell) (χ : Radial.Transition) (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R E t s : ℝ} {u : X → SourceValue} {v : X → CorrectionValue},
    System χ R E u v → 0 ≤ t → s ≤ 1 → t < s →
    (∀ n : ℕ, n < m → ∀ σ : Fin n → X, UnitDirections σ →
      lpNorm (jet σ u) 2 (volume.restrict H.larger.carrier) ≤ A * E) →
    ∀ σ : Fin m → X, UnitDirections σ →
    Extends (H.stage t) (shellConvolve (fun a => jet σ (localized χ R u (H.lowCut t s) a)))
      (nearConstant * lpNorm (jet σ u) 2 (volume.restrict (H.stage s)) +
        B * ((s-t)^m)⁻¹ * E) := by
  obtain ⟨C,hC,hb⟩ := commutator_bound H χ m
  have hp := near_nonneg
  refine ⟨nearConstant * C * A, by positivity, ?_⟩
  intro R E t s u v h ht hs hts hlow σ hσ
  let L := localized χ R (jet σ u) (H.lowCut t s)
  let W := fun a => commutator H t s χ R a σ u
  have hl : ∀ a, ContDiff ℝ ∞ (L a) :=
    localized_smooth _ _ (jet_smooth h.source σ) (H.lowCut_smooth t s)
  have hw : ∀ a, ContDiff ℝ ∞ (W a) := fun a => commutator_smooth H t s χ R a σ h.source
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨ht.trans hts.le,hs⟩
  have hL : ∀ a, tsupport (L a) ⊆ (shellG : Set X) :=
    localized_support _ _ _ ((H.lowCut_support ht hs hts).trans (H.stage_shellG hs'))
  have hW : ∀ a, tsupport (W a) ⊆ (shellG : Set X) := fun a =>
    (commutator_support H χ R a σ u ht hs hts).trans (H.stage_shellG hs')
  have he : (fun a => jet σ (localized χ R u (H.lowCut t s) a)) = L + W := by
    funext a
    change _ = L a + (_ - L a)
    exact (add_sub_cancel _ _).symm
  have hL' := near_bound L _ hl hL
    (localized_l2 χ R (memLp_compact (H.stage_compact hs') (jet_smooth h.source σ).continuous)
      (H.stage_closed _).measurableSet (H.lowCut_support ht hs hts) (H.lowCut_range t s))
  have hW' := near_bound W _ hw hW
    (fun a => hb h.scale (mul_nonneg hA h.nonneg) ht hs hts h.source hlow a σ hσ)
  rw [he,kernel_add L W hl hw (fun a => (hl a).continuous.integrable_of_hasCompactSupport
    (inside_compact (hL a))) (fun a => (hw a).continuous.integrable_of_hasCompactSupport
    (inside_compact (hW a)))]
  exact (hL'.add hW').mono (H.stage_closure ⟨ht,hts.le.trans hs⟩) (le_of_eq (by ring))

end Curvature.Extension.Classical.Interior
