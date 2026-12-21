import Curvature.Graph.Clock.Image

/-!
# Graph time and its differential

For `st:fd030-3:clock`, the clock is defined on the open image
via the unique smooth inverse. Its extension by zero is used
only to write derivatives of functions on the ambient manifold.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Clock

open NormalFoliation (Data time space)
open NormalFoliation.Data (timeField)

local notation "R" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {J I : Opens ℝ} {f : J × M → I}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)


namespace Ordered
variable (h : Ordered E f)
include h

open Coarea.ZeroShift (clock clock_deriv)

def theta (h : Ordered E f) (p : I × M) : ℝ := by
  classical
  exact if hp : p ∈ h.image then (h.diffeo.symm ⟨p,hp⟩).1.val else 0

theorem theta_apply (q : J × M) : h.theta (graphMap f q) = q.1.val := by
  have hp : graphMap f q ∈ h.image := mem_range_self q
  rw [theta,dif_pos hp]
  exact congrArg (fun w : J × M => w.1.val) (h.diffeo.symm_apply_apply q)

theorem theta_smooth : ContMDiffOn A R ∞ h.theta (range (graphMap f)) := by
  rintro _ ⟨q,rfl⟩
  obtain ⟨e,hq,he⟩ := h.local_diffeo q
  have h₀ : ContMDiff A R ∞ (clock (I := J) (M := M)) := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_subtype_val (I := R) (U := J) (n := ∞)).comp contMDiff_fst
  have heq : EqOn h.theta (clock ∘ e.symm) e.target := by
    intro p hp
    have hh : graphMap f (e.symm p) = p := (he (e.map_target hp)).trans (e.right_inv hp)
    exact (congrArg h.theta hh.symm).trans (h.theta_apply _)
  have ht : graphMap f q ∈ e.target := (he hq).symm ▸ e.map_source hq
  exact (((h₀.comp_contMDiffOn e.symm.contMDiffOn).congr heq).contMDiffAt
    (e.open_target.mem_nhds ht)).contMDiffWithinAt

theorem theta_derivative (q : J × M) (u : TangentSpace A q) :
    mvfderiv A h.theta (graphMap f q) (mfderiv A A (graphMap f) q u) = (u : ℝ × E).1 := by
  have hd := (h.theta_smooth.contMDiffAt (h.local_diffeo.isOpen_range.mem_nhds
    (mem_range_self q))).mdifferentiableAt (by simp)
  have he : h.theta ∘ graphMap f = clock := funext h.theta_apply
  have hh := mfderiv_comp_apply q hd (h.graph_smooth.mdifferentiable (by simp) q) u
  rw [he] at hh
  exact hh.symm.trans (clock_deriv q u)

theorem theta_time (q : J × M) :
    mvfderiv A h.theta (graphMap f q) (timeField E (graphMap f q)) = (speed E f q)⁻¹ := by
  have hh := h.theta_derivative q (timeField E q)
  have he : mfderiv A A (graphMap f) q (timeField E q) =
      speed E f q • timeField E (graphMap f q) := by
    rw [h.derivative]
    exact Prod.ext (mul_one _).symm (smul_zero _).symm
  rw [he,map_smul,smul_eq_mul] at hh
  exact eq_inv_of_mul_eq_one_right hh

theorem theta_space (q : J × M) (v : TangentSpace S q.2) :
    mvfderiv A h.theta (graphMap f q) (0,v) = -slope E f q v / speed E f q := by
  have hh := h.theta_derivative q (0,v)
  let w : TangentSpace A (graphMap f q) := (0,v)
  have he : mfderiv A A (graphMap f) q (0,v) =
      slope E f q v • timeField E (graphMap f q) + w := by
    rw [h.derivative]
    exact NormalFoliation.split (E := E) (slope E f q v,v)
  rw [he,map_add,map_smul,smul_eq_mul,h.theta_time] at hh
  change _ + mvfderiv A h.theta (graphMap f q) w = 0 at hh
  rw [div_eq_mul_inv,neg_mul]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hh)

end Ordered
end Curvature.Graph.Clock
