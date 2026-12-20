import Curvature.Sobolev.Grid
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Coordinate line estimates

The time interval uses derivatives within the closed slab. Its endpoints
are handled by the fundamental theorem of calculus on a closed interval.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology

namespace Curvature.Sobolev.Grid

abbrev Triple := ℝ × ℝ × ℝ

def slab (I : Set ℝ) : Set Triple := I ×ˢ univ

def slabVolume (I : Set ℝ) : Measure Triple :=
  (volume.restrict I).prod (volume.prod volume)

variable {v : Triple → ℝ} {S : Set Triple}

/-- A whole coordinate line contained in the domain. -/
private theorem full_line {u : Triple} {l : ℝ → Triple}
    (hv : ContDiffOn ℝ 1 v S) (hl : ContDiff ℝ 1 l)
    (hl' : ∀ t, HasDerivAt l u t) (hS : ∀ t, l t ∈ S)
    (hK : HasCompactSupport (v ∘ l)) (x : ℝ) :
    ‖v (l x)‖ₑ ≤ ∫⁻ t, ‖fderivWithin ℝ v S (l t) u‖ₑ := by
  have hc : ContDiff ℝ 1 (v ∘ l) :=
    contDiffOn_univ.mp (hv.comp hl.contDiffOn fun t _ ↦ hS t)
  apply (HasCompactSupport.enorm_le_lintegral_Ici_deriv hc hK x).trans
  apply (setLIntegral_le_lintegral _ _).trans_eq
  apply lintegral_congr
  intro t
  exact congrArg (‖·‖ₑ) ((hv.differentiableOn one_ne_zero _ (hS t)).hasFDerivWithinAt
    |>.comp_hasDerivAt t (hl' t) (Eventually.of_forall hS)).deriv

/-- Only the initial trace enters in the time direction. -/
private theorem finite_line {u : Triple} {l : ℝ → Triple} {a b x : ℝ}
    (hv : ContDiffOn ℝ 1 v S) (hl : ContDiff ℝ 1 l)
    (hl' : ∀ t, HasDerivAt l u t) (hS : MapsTo l (Icc a b) S)
    (hx : x ∈ Icc a b) :
    ‖v (l x)‖ₑ ≤ ‖v (l a)‖ₑ + ∫⁻ t in Icc a b, ‖fderivWithin ℝ v S (l t) u‖ₑ := by
  have hc := (hv.comp hl.contDiffOn hS).mono (Icc_subset_Icc_right hx.2)
  calc
    _ ≤ ‖v (l a)‖ₑ + ‖v (l x) - v (l a)‖ₑ := by
      simpa only [add_sub_cancel] using enorm_add_le (v (l a)) (v (l x) - v (l a))
    _ ≤ _ := by
      apply add_le_add_right
      apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hc hx.1).trans
      apply (lintegral_mono_set (Icc_subset_Icc_right hx.2)).trans_eq
      rw [← restrict_Ioo_eq_restrict_Icc]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have he := (hv.differentiableOn one_ne_zero _ (hS (Ioo_subset_Icc_self ht))).hasFDerivWithinAt
      exact congrArg (‖·‖ₑ) (he.comp_hasDerivAt t (hl' t)
        (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ h ↦ hS h)).deriv

variable {I : Set ℝ}

/-- Uniform compact spatial support, without imposing any value outside the time interval. -/
def SpatiallyCompact (v : Triple → ℝ) (I : Set ℝ) : Prop :=
  ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ x ∈ I, ∀ yz ∉ K, v (x,yz) = 0

private theorem grid_bound (hI : MeasurableSet I) (hI' : UniqueDiffOn ℝ I)
    (hv : ContDiffOn ℝ 1 v (slab I)) (hK : SpatiallyCompact v I)
    {p : ℝ × ℝ → ℝ≥0∞} (hp : Measurable p)
    (ht : ∀ x ∈ I, ∀ yz, ‖v (x,yz)‖ₑ ≤ p yz +
      ∫⁻ t in I, ‖fderivWithin ℝ v (slab I) (t,yz) (1,0,0)‖ₑ) :
    eLpNorm v (3 / 2) (slabVolume I) ≤
      (((∫⁻ y, p y) + eLpNorm (fun q ↦ fderivWithin ℝ v (slab I) q (1,0,0)) 1 (slabVolume I)) *
        eLpNorm (fun q ↦ fderivWithin ℝ v (slab I) q (0,1,0)) 1 (slabVolume I) *
        eLpNorm (fun q ↦ fderivWithin ℝ v (slab I) q (0,0,1)) 1 (slabVolume I)) ^ (1 / 3 : ℝ) := by
  classical
  obtain ⟨K,hK,hvK⟩ := hK
  have hs : MeasurableSet (slab I) := hI.prod MeasurableSet.univ
  let D := fun (e : Triple) ↦ (slab I).piecewise
    (fun q ↦ fderivWithin ℝ v (slab I) q e) (fun _ ↦ 0)
  have he (e : Triple) {q : Triple} (hq : q.1 ∈ I) :
      D e q = fderivWithin ℝ v (slab I) q e :=
    piecewise_eq_of_mem _ _ _ (show q ∈ slab I from ⟨hq, mem_univ _⟩)
  have hm (e : Triple) : Measurable fun q ↦ ‖D e q‖ₑ :=
    (((hv.continuousOn_fderivWithin (hI'.prod uniqueDiffOn_univ) le_rfl).clm_apply
      (continuousOn_const (c := e))).measurable_piecewise continuousOn_const hs).enorm
  have hq : ∀ᵐ q ∂slabVolume I, q ∈ slab I := by
    rw [slabVolume, Measure.restrict_prod_eq_prod_univ]
    exact ae_restrict_mem hs
  have hD (e : Triple) :
      eLpNorm (fun q ↦ fderivWithin ℝ v (slab I) q e) 1 (slabVolume I) =
        ∫⁻ q, ‖D e q‖ₑ ∂slabVolume I := by
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact eLpNorm_congr_ae (hq.mono fun _ h ↦ (he e h.1).symm)
  simp_rw [hD]
  apply marginal_bound (volume.restrict I) volume volume
    (hm (1,0,0)) (hm (0,1,0)) (hm (0,0,1)) hp
  filter_upwards [hq] with ⟨x,y,z⟩ hxyz
  have hx : x ∈ I := hxyz.1
  refine ⟨(ht x hx (y,z)).trans_eq ?_, ?_, ?_⟩
  · apply congrArg (p (y,z) + ·)
    exact setLIntegral_congr_fun hI fun t ht ↦ congrArg (‖·‖ₑ) (he _ (q := (t,y,z)) ht).symm
  · simp_rw [he (0,1,0) (q := (x,_,z)) hx]
    refine full_line (l := fun t ↦ (x,t,z)) hv (by fun_prop)
      (fun t ↦ (hasDerivAt_const t x).prodMk ((hasDerivAt_id' t).prodMk
        (hasDerivAt_const t z))) (fun _ ↦ ⟨hx,mem_univ _⟩) ?_ y
    refine HasCompactSupport.of_support_subset_isCompact (hK.image continuous_fst) ?_
    intro t ht
    exact ⟨(t,z), by_contra fun h ↦ ht (hvK x hx _ h), rfl⟩
  · simp_rw [he (0,0,1) (q := (x,y,_)) hx]
    refine full_line (l := fun t ↦ (x,y,t)) hv (by fun_prop)
      (fun t ↦ (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk
        (hasDerivAt_id' t))) (fun _ ↦ ⟨hx,mem_univ _⟩) ?_ z
    refine HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd) ?_
    intro t ht
    exact ⟨(y,t), by_contra fun h ↦ ht (hvK x hx _ h), rfl⟩

/-- The slab assertion of `st:fm004-1:coordinate-sobolev`. The time trace
uses planar volume. The three derivative norms use the full slab. -/
theorem coordinate_sobolev_slab {a b : ℝ} (hab : a < b)
    (hv : ContDiffOn ℝ 1 v (slab (Icc a b))) (hK : SpatiallyCompact v (Icc a b)) :
    let D := fun e q ↦ fderivWithin ℝ v (slab (Icc a b)) q e
    let μ := slabVolume (Icc a b)
    eLpNorm v (3 / 2) μ ≤
      ((eLpNorm (fun y ↦ v (a,y)) 1 volume + eLpNorm (D (1,0,0)) 1 μ) *
        eLpNorm (D (0,1,0)) 1 μ * eLpNorm (D (0,0,1)) 1 μ) ^ (1 / 3 : ℝ) := by
  dsimp only
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hc : Continuous fun y ↦ v (a,y) :=
    hv.continuousOn.comp_continuous (f := fun y ↦ (a,y))
      (by fun_prop) fun _ ↦ ⟨left_mem_Icc.mpr hab.le, mem_univ _⟩
  apply grid_bound measurableSet_Icc (uniqueDiffOn_Icc hab) hv hK hc.measurable.enorm
  intro x hx yz
  exact finite_line (l := fun t ↦ (t,yz)) hv (by fun_prop)
    (fun t ↦ (hasDerivAt_id' t).prodMk (hasDerivAt_const t yz))
    (fun _ ht ↦ ⟨ht,mem_univ _⟩) hx

/-- All three coordinate axes are whole lines in this version. -/
theorem coordinate_sobolev_triple (hv : ContDiff ℝ 1 v) (hK : HasCompactSupport v) :
    let D := fun e q ↦ fderiv ℝ v q e
    eLpNorm v (3 / 2) volume ≤
      (eLpNorm (D (1,0,0)) 1 volume * eLpNorm (D (0,1,0)) 1 volume *
        eLpNorm (D (0,0,1)) 1 volume) ^ (1 / 3 : ℝ) := by
  have hc : IsCompact (tsupport v) := hK
  have hs : SpatiallyCompact v univ := by
    refine ⟨_,hc.image continuous_snd,?_⟩
    intro x _ yz hyz
    exact by_contra fun h ↦ hyz ⟨(x,yz), subset_tsupport v h, rfl⟩
  have hh : ContDiffOn ℝ 1 v (slab univ) := hv.contDiffOn
  have ht (x : ℝ) (_ : x ∈ univ) (yz : ℝ × ℝ) :
      ‖v (x,yz)‖ₑ ≤ 0 + ∫⁻ t in (univ : Set ℝ), ‖fderivWithin ℝ v (slab univ) (t,yz) (1,0,0)‖ₑ := by
    rw [zero_add, Measure.restrict_univ]
    refine full_line (l := fun t ↦ (t,yz)) hh (by fun_prop)
      (fun t ↦ (hasDerivAt_id' t).prodMk (hasDerivAt_const t yz))
      (fun _ ↦ ⟨mem_univ _,mem_univ _⟩) ?_ x
    exact HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
      fun t ht ↦ ⟨(t,yz),subset_tsupport v ht,rfl⟩
  simpa only [slabVolume, Measure.restrict_univ, slab, univ_prod_univ, fderivWithin_univ,
    lintegral_zero, zero_add] using!
    grid_bound MeasurableSet.univ uniqueDiffOn_univ hh hs (p := fun _ ↦ 0) measurable_const ht

end Curvature.Sobolev.Grid
