import Curvature.Initial.LapseBridge.Basic
import Curvature.Initial.StripParabolic.Asymptotic

/-!
# Smooth fields on the open graph extension
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ContDiff Topology Real InnerProductSpace Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LapseBridge
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed slope strip labels)
open RicciCoordinates (Mat form)
open Continuity (times box Incoming)
open Local (rotate)
open BranchEnergy (Scalar spatial)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

theorem smooth_Z (j : Fin 2) : SmoothOn (Z H j) (U H) :=
  contMDiffOn_vectorSpace_iff_contDiffOn.mpr
    (((chart H).smooth_tangent j).comp (geometry H).inverse fun _ hx => Graph.labels_mem hx)

theorem smooth_Xj (j : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry (Xj H j)) (domain H) := (chart H).smooth_tangent j

theorem smooth_T_apply {V W : TangentField Ambient Ambient} (hV : SmoothOn V (U H))
    (hW : SmoothOn W (U H)) :
    ContDiffOn ℝ ∞ (fun x => T H x (V x) (W x)) (U H) :=
  (LocalLevels.Data.smooth_test_pair (geometry H).isOpen (smooth_T H) hV hW).contDiffOn

theorem k_symm (x : Ambient) (_ : x ∈ U H) (v w : TangentSpace I x) :
    tensor H x v w = tensor H x w v :=
  RicciCoordinates.form_symm ((smoothData H).symm x) v w

theorem T_symm (x : Ambient) (hx : x ∈ U H) (v w : TangentSpace I x) :
    T H x v w = T H x w v :=
  (levels H).combined_symm (tensor H) (k_regular H) (k_symm H) hx v w

theorem smooth_a : ContDiffOn ℝ ∞ (Function.uncurry (a H)) (domain H) :=
  (chart H).smooth_graph_lapse

theorem smooth_p : ContDiffOn ℝ ∞ (Function.uncurry (p H)) (domain H) :=
  (chart H).smooth_Na.comp (geometry H).forward (chart H).maps

theorem smooth_A (i j : Fin 2) : ContDiffOn ℝ ∞ (Function.uncurry (A H i j)) (domain H) :=
  (StripParabolic.Chart.inverse (chart H) i j).choose_spec.smooth

theorem smooth_K (i j : Fin 2) : ContDiffOn ℝ ∞ (Function.uncurry (K H i j)) (domain H) :=
  (smooth_A H i j).sub contDiffOn_const

theorem smooth_ρ : ContDiffOn ℝ ∞ (Function.uncurry (ρ H)) (domain H) :=
  (StripParabolic.Chart.density (chart H)).smooth

theorem ρ_pos (s : ℝ) (y : Plane) : 0 < ρ H s y :=
  Real.sqrt_pos.mpr (StripParabolic.Chart.det_pos (chart H) _)

theorem smooth_β (i : Fin 2) : ContDiffOn ℝ ∞ (Function.uncurry (β H i)) (domain H) :=
  (smooth_a H).mul ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff.comp_contDiffOn
    (chart H).smooth_graph_normal)

theorem smooth_J (j : Fin 2) : ContDiffOn ℝ ∞ (Function.uncurry (J H j)) (domain H) := by
  refine (((smooth_T_apply H (levels H).smooth_normal (smooth_Z H j)).comp
    (geometry H).forward (chart H).maps).neg).congr ?_
  rintro ⟨s,y⟩ hs
  change -T H (X H s y) (N H (X H s y)) (Xj H j s y) =
    -T H (X H s y) (N H (X H s y)) (Z H j (X H s y))
  rw [Z_eq H j hs.1]

theorem smooth_M (i j : Fin 2) :
    ContDiffOn ℝ ∞ (Function.uncurry (M H i j)) (domain H) := by
  refine ((smooth_T_apply H (smooth_Z H i) (smooth_Z H j)).comp (geometry H).forward
    (chart H).maps).congr ?_
  rintro ⟨s,y⟩ hs
  change T H (X H s y) (Xj H i s y) (Xj H j s y) =
    T H (X H s y) (Z H i (X H s y)) (Z H j (X H s y))
  rw [Z_eq H i hs.1,Z_eq H j hs.1]

theorem smooth_F (i : Fin 2) : ContDiffOn ℝ ∞ (Function.uncurry (F H i)) (domain H) :=
  (smooth_a H).mul (ContDiffOn.sum fun j _ => (smooth_A H i j).mul (smooth_J H j))

theorem smooth_time {v : Scalar} (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (domain H)) :
    ContDiffOn ℝ ∞ (Function.uncurry (time v)) (domain H) := by
  refine ((hv.fderiv_of_isOpen (chart H).rising.open_strip
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply (contDiffOn_const (c := ((1:ℝ),(0:Plane))))).congr ?_
  rintro ⟨s,y⟩ hs
  have hd := (hv.contDiffAt ((chart H).rising.open_strip.mem_nhds hs)).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))).deriv

theorem smooth_q : ContDiffOn ℝ ∞ (Function.uncurry (q H)) (domain H) :=
  smooth_time H (smooth_p H)

theorem smooth_dK (i j : Fin 2) : ContDiffOn ℝ ∞ (Function.uncurry (dK H i j)) (domain H) :=
  smooth_time H (smooth_K H i j)

theorem smooth_dF (i : Fin 2) : ContDiffOn ℝ ∞ (Function.uncurry (dF H i)) (domain H) :=
  smooth_time H (smooth_F H i)

theorem time_jet {v : Scalar} (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (domain H)) :
    BranchEnergy.TimeJet b v (time v) := by
  intro t ht y
  have hx : (t,y) ∈ domain H := ⟨before H ht,trivial⟩
  have hd := (hv.contDiffAt ((chart H).rising.open_strip.mem_nhds hx)).differentiableAt (by simp)
  have he : DifferentiableAt ℝ (fun s => v s y) t :=
    hd.comp t (f := fun s => (s,y)) (differentiableAt_id.prodMk (differentiableAt_const y))
  exact he.hasDerivAt.hasDerivWithinAt

theorem slice_smooth {v : Scalar} (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (domain H))
    {s : ℝ} (hs : s < c H) : ContDiff ℝ ∞ (v s) :=
  contDiffOn_univ.mp (hv.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ => ⟨hs,trivial⟩)

theorem smooth_slices {v : Scalar} (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (domain H)) :
    BranchEnergy.Smooth b v := fun _ ht => slice_smooth H hv (before H ht)

end Curvature.Initial.LapseBridge
