import Curvature.Optical.MassiveShear.Prefix.Fields
import Curvature.Strategy.Provisional.Frame.Lengths
import Curvature.Strategy.Provisional.JetFields

/-!
# The section forms of a graph face as fields of the prefix

For Lemmas `st:fd152-2:frame` and `st:fd152-2:sharp`. The graph face of level c is a global
transported chart for every constant which dominates the label comparison D and two. The second
form, the torsion, the covectors `κ, κ̄`, the form `k_P` and the scalars `d, ν` of the chart are the
fields of the prefix read in the coordinate vectors.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical
open Optical.AngularGeometry (one two)
open Optical.BoundaryOptics
open Optical.NormalData (Event Sign)
open Tensor (oneFormEquiv scalarEquiv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

local notation "𝓧" => ClosedData.cylinder 0 S R₂

/-- The datum of the graph face as an input of the initial cap, with the increasing phase. -/
theorem capDatum_input (T : TransportedDatum S) (σ : Sign) (θ : Sphere) :
    JetInput (T.phase σ) θ ((capDatum T σ θ).capInput fun _ _ => mem_univ _) where
  times := rfl
  lapse _ _ := rfl
  metric _ _ := rfl
  phase _ _ := neg_neg _

namespace PrefixLabels

variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) {k : ℕ}
  {z : ℝ × R₂}

/-- The graph face of level c as a global transported chart, for a constant which dominates the
label comparison and two. -/
def chartOf {K : ℝ} (hD : D ≤ K) (hK : 2 ≤ K) : BroadFace.Chart S K Space Space where
  time := ⟨T.pos,T.le_one⟩
  one_le := one_le_two.trans hK
  d := (L.branch H σ θ).d
  full := (L.branch H σ θ).full
  o := (L.branch H σ θ).o
  u := c
  x := (L.branch H σ θ).face c
  transport := (L.branch H σ θ).transport c
  whole := (L.branch H σ θ).whole c
  inverse := (L.branch H σ θ).inverse c
  comparison z hz v := by
    have h₁ := H.graph σ θ z.1 hz.1 (c,z.2) (0,v)
    simp only [zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at h₁
    have h₂ : ((L.branch H σ θ).transport c).γ z v v =
        T.slab.slice (z.1,(L.graphChart σ θ).X (z.1,(c,z.2)))
          (fderiv ℝ (fun y => (L.graphChart σ θ).X (z.1,y)) (c,z.2) (0,v))
          (fderiv ℝ (fun y => (L.graphChart σ θ).X (z.1,y)) (c,z.2) (0,v)) := by
      rw [Transported.γ_apply,Transported.Z]
      erw [(L.branch H σ θ).face_deriv c hz.1 z.2 v]
      rfl
    rw [h₂]
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le H.one) hD)
      (sq_nonneg _)).trans h₁.1,h₁.2.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _))⟩
  lapse z hz := by
    have h₁ := (L.branch H σ θ).lapse (z.1,(L.branch H σ θ).face c z) (ClosedData.mem hz.1)
    have h₂ := inv_anti₀ (by norm_num : (0:ℝ) < 2) hK
    rw [← one_div (2:ℝ)] at h₂
    exact ⟨h₂.trans h₁.1,h₁.2.trans (one_le_two.trans hK)⟩

include H

/-- The value of a field in the labels is its value on the coordinate vectors. -/
theorem value_planeField (F : SlotField k) (hz : z ∈ 𝓧) (v : Fin k → R₂) :
    Optical.value ((L.graphChart σ θ).planeField c F z) v = F ((L.graphChart σ θ).face c z)
      fun i => ((0:ℝ),(L.setting H σ θ c).Z z (v i)) := by
  refine (Tensor.covariant_apply _ Fin.elim0 _).symm.trans ?_
  refine ((L.graphChart σ θ).form_planeField c F z v).trans ?_
  exact congrArg (F _) (funext fun i => (L.branch_vector H σ θ c hz (v i)).symm)

theorem one_ext {F : SlotField 1} {U : Tensor R₂ 0 1} (hz : z ∈ 𝓧)
    (hU : ∀ u, oneFormEquiv R₂ U u = F ((L.graphChart σ θ).face c z)
      fun _ => ((0:ℝ),(L.setting H σ θ c).Z z u)) : U = (L.graphChart σ θ).planeField c F z :=
  Optical.ext fun v => by
    rw [value_one,hU,L.value_planeField H σ θ c F hz]
    exact congrArg (F _) (funext fun i => by rw [Subsingleton.elim i 0])

theorem two_ext {F : SlotField 2} {U : Tensor R₂ 0 2} (hz : z ∈ 𝓧)
    (hU : ∀ u w, bilinear U u w = F ((L.graphChart σ θ).face c z)
      ![((0:ℝ),(L.setting H σ θ c).Z z u),((0:ℝ),(L.setting H σ θ c).Z z w)]) :
    U = (L.graphChart σ θ).planeField c F z :=
  Optical.ext fun v => by
    rw [value_two,hU,L.value_planeField H σ θ c F hz]
    exact congrArg (F _) (funext fun i => by fin_cases i <;> rfl)

theorem chi_eq (hz : z ∈ 𝓧) :
    (L.setting H σ θ c).χ z = (L.graphChart σ θ).planeField c (chiField T σ θ) z :=
  L.two_ext H σ θ c hz fun u w => by
    rw [(L.setting H σ θ c).chi_chart (chart_mem_maximalAtlas (0:Space)) hz (mem_univ _),
      (L.carries H σ θ c).lift_eq hz,(L.carries H σ θ c).lift_eq hz]
    exact congrArg (fun B : _root_.Curvature.Chart.Form (ℝ × Space) => B _ _)
      ((L.carries H σ θ c).data.chi_eq (p := (L.setting H σ θ c).Φ z) hz.1)

theorem zeta_eq (hz : z ∈ 𝓧) :
    (L.setting H σ θ c).zeta z = (L.graphChart σ θ).planeField c (zetaField T σ θ) z :=
  L.one_ext H σ θ c hz fun u => (L.carries H σ θ c).zeta_value hz u

theorem kappaBar_eq (hz : z ∈ 𝓧) :
    (L.setting H σ θ c).kappaBar z = (L.graphChart σ θ).planeField c (kappaBarField T σ θ) z :=
  L.one_ext H σ θ c hz fun u => (L.carries H σ θ c).kappaBar_value hz u

theorem kappa_eq (hz : z ∈ 𝓧) :
    (L.setting H σ θ c).kappa z = (L.graphChart σ θ).planeField c (kappaField T σ θ) z :=
  L.one_ext H σ θ c hz fun u => by
    rw [(L.setting H σ θ c).kappa_chart (chart_mem_maximalAtlas (0:Space)) hz (mem_univ _),
      (L.carries H σ θ c).lift_eq hz]
    exact DFunLike.congr_fun
      ((L.carries H σ θ c).data.kappa_eq (p := (L.setting H σ θ c).Φ z) hz.1) _

theorem second_eq (hz : z ∈ 𝓧) :
    (L.setting H σ θ c).kP z = (L.graphChart σ θ).planeField c (secondField T σ θ) z :=
  L.two_ext H σ θ c hz fun u w => by
    have hp : (L.setting H σ θ c).Φ z ∈ ClosedData.cylinder 0 S Space := ClosedData.mem hz.1
    have h₁ := (L.carries H σ θ c).proj_lift hz u
    have h₂ := (L.carries H σ θ c).proj_lift hz w
    have h₃ := ClosedData.k_cartesian (capDatum T σ θ) (fun _ _ => mem_univ _)
      ((L.setting H σ θ c).Φ z) ((L.setting H σ θ c).Z z u) ((L.setting H σ θ c).Z z w)
    have h₄ := (capDatum_input T σ θ).k hp ((L.setting H σ θ c).Z z u) ((L.setting H σ θ c).Z z w)
    refine (bilinear_ofBilinear _ _ _).trans (h₃.trans (h₄.symm.trans ?_))
    exact congrArg₂ (fun a b => ((T.phase σ).jet ((L.setting H σ θ c).Φ z) θ).k a b) h₁.symm h₂.symm

/-- The two scalars `d` and `ν` of the face. -/
theorem defects_eq (hz : z ∈ 𝓧) :
    (L.setting H σ θ c).defect z = ((T.phase σ).jet ((L.graphChart σ θ).face c z) θ).d ∧
      (L.setting H σ θ c).d.nu ((L.setting H σ θ c).Φ z) =
        ((T.phase σ).jet ((L.graphChart σ θ).face c z) θ).nu := by
  have h₁ := ClosedData.defect_cartesian (capDatum T σ θ) (fun _ _ => mem_univ _)
    (z := (L.setting H σ θ c).Φ z) (ClosedData.mem hz.1)
  have h₂ := jet_defects (capDatum_input T σ θ) (z := (L.setting H σ θ c).Φ z) (ClosedData.mem hz.1)
  exact ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩

end PrefixLabels
end Curvature.Strategy.Provisional
