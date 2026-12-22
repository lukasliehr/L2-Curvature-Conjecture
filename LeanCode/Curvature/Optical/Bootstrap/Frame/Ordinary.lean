import Curvature.Optical.Bootstrap.Frame.Scalar
import Curvature.Optical.Bootstrap.Prefix.Positive

/-!
# Ordinary and initial bounds in the broad-face conventions

Both area endpoints are controlled by the prescribed cap row.
Use the same coefficient for all six smooth fields and preserve
the order of their covariant slots.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X)
open Sharp.Frame (Leaf SlabField frameLength)
open Sharp.PlaneSobolev (C C_pos half_range)
open Heat.Plane (Comparable)
open Sobolev (classicalGradient)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Root (areaCost areaCost_pos twoCost fourCost)

variable {K₀ η s h z : ℝ} {σ : Sign} {w₀ : Sphere} {p : Heat.Profiles} {q : ℕ}

def fieldCost (K₀ : ℝ) :=
  K₀ + max (areaCost K₀ 0) (max (areaCost K₀ 1) (areaCost K₀ 2))

def initialCost (K₀ : ℝ) :=
  K₀ + (√K₀ * twoCost K₀ + K₀^(1/(4:ℝ)) * fourCost K₀)

def broadCost (K₀ : ℝ) := max (initialCost K₀) (3 * fieldCost K₀)

theorem le_fieldCost (h₀ : 0 < K₀) : K₀ ≤ fieldCost K₀ :=
  le_add_of_nonneg_right ((areaCost_pos h₀ 0).le.trans (le_max_left _ _))

theorem le_broadCost (h₀ : 0 < K₀) : K₀ ≤ broadCost K₀ :=
  ((le_fieldCost h₀).trans (le_mul_of_one_le_left (h₀.le.trans (le_fieldCost h₀))
    (by norm_num : (1:ℝ) ≤ 3))).trans (le_max_right _ _)

theorem fieldCost_le (hq : q ≤ 2) : K₀ + areaCost K₀ q ≤ fieldCost K₀ := by
  apply add_le_add_right
  interval_cases q
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

namespace Root

variable (P : Comparable K₀)

theorem initial_bound (hη : η ∈ Icc 0 1) (h : coordinate P ≤ ENNReal.ofReal (K₀*η)) :
    eLpNorm (fun y => P.matrix y - 1) ⊤ volume +
    eLpNorm (classicalGradient P.matrix) 2 volume +
    eLpNorm (fun y => (plane P).frame y - 1) ⊤ volume +
    (eLpNorm (frameLength P (frame P)) 2 P.μ +
      eLpNorm (frameLength P (frame P)) 4 P.μ) ≤ ENNReal.ofReal (initialCost K₀ * η) := by
  obtain ⟨h₂,h₄⟩ := frame_bound P h
  have h₂' := (Sharp.Frame.leaf_two P _).1.trans (mul_le_mul_right h₂ _)
  have h₄' := (Sharp.Frame.leaf_norm P _ 4).1.trans (mul_le_mul_right h₄ _)
  rw [ENNReal.toReal_ofNat] at h₄'
  rw [add_right_comm (eLpNorm (fun y => P.matrix y - 1) ⊤ volume)]
  have hc : (plane P).deviation + eLpNorm (classicalGradient P.matrix) 2 volume ≤
      ENNReal.ofReal (K₀*η) := le_trans (le_trans le_self_add le_self_add) h
  have hp := P.pos
  have hn := hη.1
  have hC := C_pos half_range
  have ht : 0 ≤ twoCost K₀ := by unfold twoCost; positivity
  have hf : 0 ≤ fourCost K₀ := by unfold fourCost; positivity
  refine (add_le_add hc (add_le_add h₂' h₄')).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold initialCost
  ring

end Root

theorem endpoint_change {K : ℝ} (P : Comparable K₀) (R : Comparable K)
    (hg : P.g = R.g) (F : Field q) (m : ℝ≥0∞) :
    eLpNorm (fun y => Tensor.metricNorm (P.riemannian.flat y) (F y)) m P.μ =
      eLpNorm (fun y => Tensor.metricNorm (R.riemannian.flat y) (F y)) m R.μ := by
  rcases P with ⟨_,g,_,_,_⟩
  rcases R with ⟨_,g',_,_,_⟩
  change g = g' at hg
  subst g'
  rfl

namespace Branch

variable {B : Branch K₀ s σ w₀} (A : B.Bounds z p h η) (hη : η ∈ Icc 0 1)

def FieldBound (B : Branch K₀ s σ w₀) (z η : ℝ) (F : SlabField 0 q) : Prop :=
  (B.chart z).E₁ F ≤ ENNReal.ofReal (K₀*η) ∧
  CapFields.half (B.P₀ z) (fun y => F (0,y)) ≤ ENNReal.ofReal (K₀*η)

include A

theorem Bounds.chi_fields : B.FieldBound z η (B.chart z).χ :=
  ⟨A.chi,le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans
    le_self_add le_self_add) le_self_add) le_self_add) le_self_add) le_self_add) le_self_add)
    A.cap.half⟩

theorem Bounds.kP_fields : B.FieldBound z η (B.chart z).kP :=
  ⟨A.kP,le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans
    le_add_self le_self_add) le_self_add) le_self_add) le_self_add) le_self_add) le_self_add)
    A.cap.half⟩

theorem Bounds.kappa_fields : B.FieldBound z η (B.chart z).kappa :=
  ⟨A.kappa,le_trans (le_trans (le_trans (le_trans (le_trans (le_trans
    le_add_self le_self_add) le_self_add) le_self_add) le_self_add) le_self_add) A.cap.half⟩

theorem Bounds.kappaBar_fields : B.FieldBound z η (B.chart z).kappaBar :=
  ⟨A.kappaBar,le_trans (le_trans (le_trans (le_trans (le_trans
    le_add_self le_self_add) le_self_add) le_self_add) le_self_add) A.cap.half⟩

theorem Bounds.zeta_fields : B.FieldBound z η (B.chart z).zeta :=
  ⟨A.zeta,le_trans (le_trans (le_trans (le_trans
    le_add_self le_self_add) le_self_add) le_self_add) A.cap.half⟩

theorem Bounds.defect_fields : B.FieldBound z η (scalarField (B.geometry z).defect) :=
  ⟨A.defect,le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) A.cap.half⟩

include hη

set_option maxHeartbeats 850000 in
theorem Bounds.ordinary {F : SlabField 0 q} (hq : q ≤ 2) (hf : B.FieldBound z η F) :
    (B.chart z).ordinary F ≤ ENNReal.ofReal (fieldCost K₀ * η) := by
  have ht := left_mem_Icc.mpr B.time.1.le
  have hp := zero_lt_one.trans_le B.one
  have hn := hη.1
  have hq' := areaCost_pos hp q
  have hc := Root.field_bound (B.P₀ z) hη A.cap.coordinate _ hf.2
  rw [BroadFace.Chart.ordinary,add_assoc]
  refine (add_le_add (d := ENNReal.ofReal (areaCost K₀ q * η)) hf.1 ?_).trans ?_
  · have hg : ((B.chart z).P 0).g = (B.P₀ z).g := funext ((B.chart z).P_g ht)
    have he (m) : (B.chart z).cap F m =
        eLpNorm (fun y => Tensor.metricNorm ((B.P₀ z).riemannian.flat y) (F (0,y))) m
          (B.P₀ z).μ :=
      endpoint_change ((B.chart z).P 0) (B.P₀ z) hg (fun y => F (0,y)) m
    rw [he,he]
    exact hc
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (fieldCost_le hq) hn)

theorem Bounds.initial :
    (B.chart z).initialSize (Root.frame (B.P₀ z)) ≤ ENNReal.ofReal (broadCost K₀ * η) := by
  unfold BroadFace.Chart.initialSize BroadFace.Chart.initialGradient BroadFace.Chart.area
  rw [(B.chart z).P_eq (left_mem_Icc.mpr B.time.1.le)]
  exact (Root.initial_bound (B.P₀ z) hη A.cap.coordinate).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.1))

theorem Bounds.three :
    let G := B.chart z
    G.ordinary G.χ + G.ordinary G.zeta + G.ordinary G.kappaBar ≤
      ENNReal.ofReal (broadCost K₀ * η) := by
  have h₀ := zero_lt_one.trans_le B.one
  have hf := h₀.trans_le (le_fieldCost h₀)
  have ht := hη.1
  refine (add_le_add (add_le_add (A.ordinary hη (by decide) A.chi_fields)
    (A.ordinary hη (by decide) A.zeta_fields))
    (A.ordinary hη (by decide) A.kappaBar_fields)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (le_max_right (initialCost K₀) (3 * fieldCost K₀)) ht)

end Branch
end Curvature.Optical.Bootstrap
