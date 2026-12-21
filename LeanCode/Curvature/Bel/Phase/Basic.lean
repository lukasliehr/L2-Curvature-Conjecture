import Curvature.Bel.Phase.Chart
import Curvature.Bel.LevelCoordinate

/-!
# Optical data in a comparison chart

Lemma 19.39 (`st:fd021-1:phase`). The time row is fixed by the
normalization. Inserting the spatial vector L−T in the phase
differential gives a strictly positive value even on the cap.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

structure Phase (R : OpticalChart) where
  u : ChartPoint → ℝ
  b : ChartPoint → ℝ
  L : ChartPoint → ChartPoint
  smoothu : ChartSmooth R.O u
  smoothb : ChartSmooth R.O b
  smoothL : ChartSmooth R.O L
  positive : ∀ p ∈ R.O, 0 < b p
  null : ∀ p ∈ R.O, R.g p (L p) (L p) = 0
  differential : ∀ p ∈ R.O, ∀ X, fderivWithin ℝ u R.O p X = (b p)⁻¹ * R.g p (L p) X
  normalized : ∀ p ∈ R.O, -R.g p (R.T p) (L p) = 1

namespace Phase

variable {R : OpticalChart} (P : Phase R) {p : ChartPoint}

def level (v : ℝ) : Set ChartPoint := {p ∈ R.O | P.u p = v}

def sectionSet (t v : ℝ) := P.level v ∩ R.leaf t

def N (p : ChartPoint) := P.L p - R.T p

theorem pair (hp : p ∈ R.O) : R.g p (P.L p) (R.T p) = -1 := by
  rw [R.symm hp,← P.normalized p hp,neg_neg]

theorem future (hp : p ∈ R.O) : R.futureCausal p (P.L p) := by
  have hn : P.L p ≠ 0 := by
    intro he
    have hh := P.pair hp
    rw [he,map_zero,zero_apply] at hh
    norm_num at hh
  exact ⟨hn,(P.null p hp).le,(P.pair hp).trans_lt neg_one_lt_zero⟩

theorem normal_data (hp : p ∈ R.O) :
    R.g p (R.T p) (P.N p) = 0 ∧ R.g p (P.N p) (P.N p) = 1 := by
  have he : R.g p (R.T p) (P.L p) = -1 := (R.symm hp _ _).trans (P.pair hp)
  simp only [N,map_sub,sub_apply,he,P.pair hp,P.null p hp,R.unit p hp]
  norm_num

theorem time (hp : p ∈ R.O) : (R.n p • P.L p).1 = 1 := by
  have he := P.normalized p hp
  rw [R.normal p hp,neg_mul,neg_neg] at he
  exact he

theorem tangent (hp : p ∈ R.O) :
    LinearMap.ker (fderivWithin ℝ P.u R.O p).toLinearMap =
      LinearMap.ker (R.g p (P.L p)).toLinearMap := by
  ext X
  change fderivWithin ℝ P.u R.O p X = 0 ↔ R.g p (P.L p) X = 0
  rw [P.differential p hp]
  simp [(P.positive p hp).ne']

theorem spatial_nonzero (hp : p ∈ R.O) :
    (fderivWithin ℝ P.u R.O p).comp (ContinuousLinearMap.inr ℝ ℝ ChartSpace) ≠ 0 := by
  intro he
  have ht := (R.spatial_iff hp (P.N p)).mp (P.normal_data hp).1
  have hh : fderivWithin ℝ P.u R.O p (P.N p) = 0 := by
    have ha : ContinuousLinearMap.inr ℝ ℝ ChartSpace (P.N p).2 = P.N p :=
      Prod.ext ht.symm rfl
    exact (congrArg (fderivWithin ℝ P.u R.O p) ha.symm).trans (DFunLike.congr_fun he _)
  rw [P.differential p hp,N,map_sub,P.null p hp,P.pair hp] at hh
  simp [(P.positive p hp).ne'] at hh

theorem axis_nonzero (hp : p ∈ R.O) :
    ∃ i : Spatial, fderivWithin ℝ P.u R.O p (0,Sobolev.axis i) ≠ 0 :=
  LevelCoordinate.nonzero_axis (P.spatial_nonzero hp)

theorem compact_level (v : ℝ) {D : Set ChartPoint} (hD : IsCompact D) (hs : D ⊆ R.O) :
    IsCompact (D ∩ P.level v) := by
  have he : D ∩ P.level v = {p ∈ D | P.u p = v} := by
    ext x
    exact and_congr_right (fun h => and_iff_right (hs h))
  rw [he]
  exact hD.of_isClosed_subset (hD.isClosed.isClosed_eq
    (P.smoothu.smoothOn.continuousOn.mono hs) continuousOn_const) (fun _ hx => hx.1)

theorem exists_extension : ∃ f, ContDiffOn ℝ ∞ f R.W ∧ EqOn f P.u R.O := by
  rw [R.O_eq]
  exact ChartSmooth.extend_side (R.O_eq ▸ P.smoothu) R.openW R.allowed_closed

def extension : ChartPoint → ℝ := P.exists_extension.choose

theorem extension_smooth : ContDiffOn ℝ ∞ P.extension R.W :=
  P.exists_extension.choose_spec.1

theorem extension_eq : EqOn P.extension P.u R.O :=
  P.exists_extension.choose_spec.2

theorem extension_deriv (hp : p ∈ R.O) :
    fderiv ℝ P.extension p = fderivWithin ℝ P.u R.O p :=
  (ChartSmooth.derivative_eq R.unique R.openW P.extension_smooth
    (fun _ hx => P.extension_eq hx.1) hp (R.sub hp)).symm

/-- Only the spatial differential is tested. -/
def domain : Set ChartPoint := {p ∈ R.W |
  (fderiv ℝ P.extension p).comp (ContinuousLinearMap.inr ℝ ℝ ChartSpace) ≠ 0}

theorem domain_open : IsOpen P.domain := by
  have hc := P.extension_smooth.continuousOn_fderiv_of_isOpen R.openW (by simp)
  exact (hc.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ ChartSpace))).isOpen_inter_preimage
    R.openW isClosed_singleton.isOpen_compl

theorem subset : R.O ⊆ P.domain :=
  fun _ hp => ⟨R.sub hp,by rw [P.extension_deriv hp]; exact P.spatial_nonzero hp⟩

end Phase
end Curvature.Bel
