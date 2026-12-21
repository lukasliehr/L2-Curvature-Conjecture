import Curvature.Initial.Double.Complex
import Curvature.Initial.Double.Trace
import Curvature.Initial.Continuity.Frame

/-!
# Directional Hessian seminorm

For Definition 62.1(1), `st:initial-dd:setting`, only the second
test vector is constrained to be tangential. The supremum is a
finite maximum on the two metric unit spheres, for real as well as
complex Hessians.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)
open Continuity (invRoot invRoot_pos frame_pairing)

variable {M : Metric} {x : Ambient}

theorem Metric.unit_compact (hx : x ∈ M.Ω) :
    IsCompact {v | M.length x v = 1} := by
  let L := euclideanOperator (invRoot (M.g x))
  have he (v : Ambient) : M.length x (L v) = ‖v‖ := by
    unfold Metric.length Continuity.length L
    rw [frame_pairing (M.positive x hx),real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have hs : {v | M.length x v = 1} = L '' Metric.sphere 0 1 := by
    ext v
    constructor
    · intro hv
      let u := euclideanOperator (invRoot (M.g x))⁻¹ v
      have hu : L u = v := by
        unfold L u
        rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.mpr (invRoot_pos (M.positive x hx)).det_pos.ne'),euclideanOperator_one]
      have hn : ‖u‖ = 1 := (he u).symm.trans ((congrArg (M.length x) hu).trans hv)
      exact ⟨u,by rw [Metric.mem_sphere,dist_zero_right,hn],hu⟩
    · rintro ⟨u,hu,rfl⟩
      rw [Metric.mem_sphere,dist_zero_right] at hu
      exact (he u).trans hu
  rw [hs]
  exact (isCompact_sphere _ _).image L.continuous

namespace Phase
variable (p : Phase M)

def tests (x : Ambient) := {z : Ambient × Ambient |
  M.length x z.1 = 1 ∧ M.length x z.2 = 1 ∧ M.dot x z.2 (p.N x) = 0}

def supremum {E : Type*} [NormedAddCommGroup E] (x : Ambient) (T : Ambient → Ambient → E) :=
  sSup ((fun z : Ambient × Ambient => ‖T z.1 z.2‖) '' p.tests x)

def realSize (f : Ambient → ℝ) (x : Ambient) := p.supremum x (fun v w => M.hess f x v w)
def complexSize (f : Ambient → ℂ) (x : Ambient) := p.supremum x (M.complexHessian f x)

variable (hx : x ∈ M.Ω)
include hx

theorem tests_compact : IsCompact (p.tests x) := by
  have hh : p.tests x = {v | M.length x v = 1} ×ˢ
      ({w | M.length x w = 1} ∩ {w | M.dot x w (p.N x) = 0}) := rfl
  rw [hh]
  exact (Metric.unit_compact hx).prod ((Metric.unit_compact hx).inter_right
    (isClosed_eq ((M.dot x).flip (p.N x)).continuous continuous_const))

theorem tests_nonempty : (p.tests x).Nonempty := by
  obtain ⟨b,hb⟩ := p.plane_basis hx
  have he : M.length x (b 0).val = 1 := by
    have hh : M.dot x (b 0).val (b 0).val = 1 := (hb 0 0).trans (if_pos rfl)
    change Real.sqrt (M.dot x _ _) = 1
    rw [hh,Real.sqrt_one]
  exact ⟨((b 0).val,(b 0).val),he,he,(p.mem_plane hx _).mp (b 0).property⟩

theorem attained {E : Type*} [NormedAddCommGroup E] {T : Ambient → Ambient → E}
    (hc : Continuous (fun z : Ambient × Ambient => T z.1 z.2)) :
    ∃ z ∈ p.tests x, ‖T z.1 z.2‖ = p.supremum x T ∧
      ∀ y ∈ p.tests x, ‖T y.1 y.2‖ ≤ p.supremum x T := by
  let H (z : Ambient × Ambient) := ‖T z.1 z.2‖
  have hi := (p.tests_compact hx).image hc.norm
  obtain ⟨z,hz,he⟩ := hi.sSup_mem ((p.tests_nonempty hx).image H)
  exact ⟨z,hz,he,fun y hy => le_csSup hi.bddAbove (mem_image_of_mem H hy)⟩

theorem real_attained (f : Ambient → ℝ) :
    ∃ z ∈ p.tests x, ‖M.hess f x z.1 z.2‖ = p.realSize f x ∧
      ∀ y ∈ p.tests x, ‖M.hess f x y.1 y.2‖ ≤ p.realSize f x :=
  p.attained hx (T := fun u v => M.hess f x u v) (M.hess f x).continuous₂

theorem complex_attained (f : Ambient → ℂ) :
    ∃ z ∈ p.tests x, ‖M.complexHessian f x z.1 z.2‖ = p.complexSize f x ∧
      ∀ y ∈ p.tests x, ‖M.complexHessian f x y.1 y.2‖ ≤ p.complexSize f x := by
  refine p.attained hx (T := M.complexHessian f x) ?_
  have hh := (Complex.continuous_ofReal.comp (M.hess (fun y => (f y).re) x).continuous₂).add
    ((Complex.continuous_ofReal.comp (M.hess (fun y => (f y).im) x).continuous₂).mul
      (continuous_const (y := Complex.I)))
  exact hh.congr fun z => Complex.re_add_im (M.complexHessian f x z.1 z.2)

end Phase
end Curvature.Initial.Double
