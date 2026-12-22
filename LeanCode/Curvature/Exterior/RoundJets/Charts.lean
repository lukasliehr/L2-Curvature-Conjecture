import Curvature.Initial.RoundConnection
import Curvature.Initial.RotationCharts.Metric
import Curvature.Optical.JetDifference

/-!
# Six angular charts for the exterior phase

Lemma 70.29 (`st:fd094-2:round-jets`). Use the ordered hemisphere
coordinates of the initial construction. The larger unit disk gives
an open extension past the closed disk of radius √3/2.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Real RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Exterior.RoundJets

open Angular (Sphere Space ChartPlane)
open Initial Initial.Local
open Rotation (project patch sign)
open Optical.JetProducts (jet)

abbrev Index := Rotation.Index
abbrev position := Rotation.inverse

def U := ball (0 : ChartPlane) (√3 / 2)

def omega (c : Index) (z : ChartPlane) : Sphere := Coercivity.radial (position c z)

variable (c : Index) {z : ChartPlane} {w : Sphere}

theorem omega_val (hz : z ∈ ball (0 : ChartPlane) 1) :
    (omega c z).val = position c z := by
  obtain ⟨p,_,he⟩ := Rotation.inverse_mem c hz
  rw [omega,position,← he,Coercivity.radial_unit]

theorem omega_project (hw : w ∈ patch 0 c) : omega c (project c w.val) = w := by
  rw [omega,position,Rotation.left hw,Coercivity.radial_unit]

theorem omega_mem (hz : z ∈ ball (0 : ChartPlane) 1) : omega c z ∈ patch 0 c := by
  obtain ⟨p,hp,he⟩ := Rotation.inverse_mem c hz
  rwa [show omega c z = p from Subtype.ext ((omega_val c hz).trans he.symm)]

theorem omega_smooth : ContMDiffOn 𝓘(ℝ,ChartPlane) (𝓡 2) ∞ (omega c) (ball 0 1) := by
  intro z hz
  have hr := Coercivity.radial_smooth (omega c z)
  rw [omega_val c hz] at hr
  exact hr.comp_contMDiffWithinAt z ((Rotation.inverse_smooth c).contMDiffOn z hz)

/-- Deletion is the forward chart, with the sign chosen by the hemisphere. -/
def chart : OpenPartialHomeomorph Sphere ChartPlane where
  toFun := fun p => project c p.val
  invFun := omega c
  source := patch 0 c
  target := ball 0 1
  map_source' _ hp := Rotation.project_ball hp
  map_target' _ hz := omega_mem c hz
  left_inv' _ hp := omega_project c hp
  right_inv' z hz := by rw [omega_val c hz,position,Rotation.right]
  open_source := Rotation.open_patch _ _
  open_target := isOpen_ball
  continuousOn_toFun :=
    ((Rotation.project_smooth c).continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := (omega_smooth c).continuousOn

theorem chart_smooth : chart c ∈ maximalAtlas (𝓡 2) ∞ Sphere := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  exact ⟨((Rotation.project_smooth c).contMDiff.comp contMDiff_coe_sphere).contMDiffOn,
    omega_smooth c⟩

theorem radius_sq : (√3 / 2 : ℝ)^2 = 3/4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem closed_inside : closedBall (0 : ChartPlane) (√3 / 2) ⊆ ball 0 1 :=
  closedBall_subset_ball (by nlinarith [radius_sq])

theorem inside : U ⊆ ball (0 : ChartPlane) 1 :=
  ball_subset_closedBall.trans closed_inside

theorem radicand_lower (hz : z ∈ U) : 1/4 < 1 - ‖z‖^2 := by
  have h := mem_ball_zero_iff.mp hz
  nlinarith [radius_sq, norm_nonneg z]

theorem small_iff (hp : w ∈ patch 0 c) :
    project c w.val ∈ U ↔ w ∈ patch (1/2) c := by
  have hs := Rotation.norm_sq c w.val
  rw [Rotation.unit] at hs
  change 0 < sign c * w.val c.1 at hp
  change _ ↔ 1/2 < sign c * w.val c.1
  rw [U,mem_ball_zero_iff]
  have h : 0 < √3 / 2 := by positivity
  constructor <;> intro hx <;>
    nlinarith [radius_sq,norm_nonneg (project c w.val)]

theorem image : omega c '' U = patch (1/2) c := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine (small_iff c (omega_mem c (inside hz))).mp ?_
    rwa [omega_val c (inside hz),position,Rotation.right]
  · intro hp
    have hh := Rotation.narrow c (subset_closure hp)
    exact ⟨_,(small_iff c hh).mpr hp,omega_project c hh⟩

theorem cover (p : Sphere) : ∃ c : Index, ∃ z ∈ U, omega c z = p := by
  obtain ⟨c,hc⟩ := Rotation.cover (le_refl (1/2:ℝ)) p
  exact ⟨c,show p ∈ omega c '' U from (image c).symm ▸ hc⟩

/-- Uniform compactness argument for both position and connection coefficients. -/
theorem uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Index → ChartPlane → E} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (ball 0 1)) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i : Index, ∀ z ∈ U, jet m (f i) z ≤ B := by
  choose B hB hb using fun i => Optical.JetProducts.compact isOpen_ball
    (isCompact_closedBall _ _) closed_inside (hf i) m
  have h (i : Index) : B i ≤ ∑ j, B j :=
    Finset.single_le_sum (f := B) (fun j _ => zero_le_one.trans (hB j)) (Finset.mem_univ _)
  exact ⟨_,(hB (0,true)).trans (h _),fun i z hz =>
    (hb i z (ball_subset_closedBall hz)).trans (h i)⟩

theorem chart_jets (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i : Index, ∀ z ∈ U, jet m (position i) z ≤ B :=
  uniform Rotation.inverse_smooth m

end Curvature.Exterior.RoundJets
