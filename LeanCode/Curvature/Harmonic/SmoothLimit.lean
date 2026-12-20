import Curvature.Harmonic.Localization
import Curvature.Harmonic.Integrability
import Curvature.Sobolev.RealEmbedding
import Curvature.Analysis.Partition

/-!
# Recovering a smooth metric from local Sobolev representatives

For `sc:harmonic:ricci-flat-smooth`, the open neighbourhood and the
representatives may depend on the order. The continuous metric itself
agrees pointwise with the embedded representatives near the given point.
-/

open Filter MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates.Difference

open Weighted (vol)

/-- All nine entries use the same neighbourhood of agreement at this order. -/
def LocalRegular (n : ℕ) (g : X 3 → Mat 3) (x : X 3) : Prop :=
  ∃ (V : Region₃) (u : Fin 3 → Fin 3 → Scalar), x ∈ V ∧ (∀ i j, Regular n (u i j)) ∧
    ∀ i j, u i j =ᵐ[vol V] fun y => g y i j

variable {Ω : Region₃} {Λ : ℝ} {g : X 3 → Mat 3} {H : X 3 → Jet 3}
    {K : X 3 → Fin 3 → Jet 3} {x : X 3} {n : ℕ}

theorem local_two (w : OrderedJets Ω g H K) (hx : x ∈ Ω) : LocalRegular 2 g x := by
  obtain ⟨η,hη,_,hk,hs,⟨V,ho,hV,he⟩,_⟩ :=
    euclidean_cutoff (isCompact_singleton (x := x)) Ω.isOpen (singleton_subset_iff.mpr hx)
  refine ⟨⟨V,ho⟩,fun i j y => η y * g y i j,hV (mem_singleton x),
    cutoff_regular w hη hk hs,fun i j => ?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  rw [he y hy,one_mul]

theorem Regular.representative {u : Scalar} (hu : Regular (n+2) u) :
    ∃ v : Scalar, ContDiff ℝ n v ∧ v =ᵐ[volume] u := by
  have ht : (n : ℝ) + (3 : ℕ) / 2 < ((n+2 : ℕ) : ℝ) := by
    push_cast
    linarith
  obtain ⟨w,hw⟩ := (Sobolev.Hs.mem_real_integer_iff (n+2) _).mpr hu.partials
  have ha := Sobolev.Hs.realRepresentative_ae
    ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans_lt ht) w (Nat.cast_nonneg _)
  rw [hw] at ha
  exact ⟨_, Sobolev.Hs.realRepresentative_contDiff ht w, ha.trans hu.mem.coeFn_toLp⟩

theorem LocalRegular.contDiffAt (h : LocalRegular (n+2) g x) (hc : ContinuousOn g Ω)
    (hx : x ∈ Ω) : ContDiffAt ℝ n g x := by
  obtain ⟨V,u,hxV,hu,he⟩ := h
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap {
    toFun A := Matrix.of A
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have ho := V.isOpen.inter Ω.isOpen
  have hcoord (i j : Fin 3) : ContDiffAt ℝ n (fun y => g y i j) x := by
    obtain ⟨v,hv,ha⟩ := (hu i j).representative
    have hu' : v =ᵐ[volume.restrict ((V : Set (X 3)) ∩ Ω)] fun y => g y i j :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (EventuallyEq.trans (ae_restrict_of_ae ha) (he i j))
    have he' := Measure.eqOn_open_of_ae_eq hu' ho hv.continuous.continuousOn
      ((coord i j).continuous.comp_continuousOn (hc.mono inter_subset_right))
    exact hv.contDiffAt.congr_of_eventuallyEq
      (he'.symm.eventuallyEq_of_mem (ho.mem_nhds ⟨hxV,hx⟩))
  have hs : ContDiffAt ℝ n (fun y i j => g y i j) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hcoord i)
  exact L.contDiff.contDiffAt.comp x hs

theorem smooth_of_local (hw : WeakHarmonicRicciFlat Ω Λ g)
    (h : ∀ x ∈ Ω, ∀ n : ℕ, LocalRegular (n+2) g x) :
    ContDiffOn ℝ ∞ g Ω ∧ ∀ y ∈ Ω, (∀ j, gauge g j y = 0) ∧ ricci g y = 0 := by
  have hs : ContDiffOn ℝ ∞ g Ω := Ω.isOpen.contDiffOn_iff.mpr fun x hx =>
    contDiffAt_infty.mpr fun n => (h x hx n).contDiffAt hw.1.continuous hx
  have hm : Metric₁ g Ω := ⟨Ω.isOpen,hs.of_le (by simp),hw.1.positive⟩
  have he := (weak_iff_classical hw.1 (by simpa using contDiffOn_infty.mp hs 2)).mp hw
  exact ⟨hs, fun y hy => ⟨(hm.harmonic_iff hy).mp (he y hy).1,(he y hy).2⟩⟩

/-- Vanishing of the coordinate array gives vanishing of the geometric
Ricci form on every pair of vectors. -/
theorem geometric_ricci_zero (hc : Comparable Ω Λ g) (hs : ContDiffOn ℝ ∞ g Ω)
    (hx : x ∈ Ω) (hr : ricci g x = 0) : Chart.ricci (field g) x = 0 := by
  have hm : Metric₂ g Ω := ⟨Ω.isOpen,by simpa using contDiffOn_infty.mp hs 2,hc.symmetric,
    fun y hy => (hc.positive y hy).det_pos.ne'⟩
  ext u v
  conv_lhs => rw [← (basis 3).sum_repr u, ← (basis 3).sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, basis_apply,
    ← ricci_chart hm hs hx, hr, Matrix.zero_apply, smul_zero, Finset.sum_const_zero, zero_apply]

end Curvature.RicciCoordinates.Difference
