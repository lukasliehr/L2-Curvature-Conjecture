import Curvature.Exterior.RoundJets.Slice
import Curvature.Initial.Bounds.Norms

/-!
# Round tensor components

For `st:fd094-2:round-jets`, the flat output connection commutes
with a fixed linear map, in particular with every Cartesian
coordinate. For Euclidean outputs the square sum is exactly the
one used by the initial angular estimates.
-/

open Filter Metric Set
open scoped ContDiff Real Topology
noncomputable section

namespace Curvature.Exterior.RoundJets

open Angular (Sphere Space)
open Initial.Cap.Outer (Pair lift)
open Initial.CapArea (Frame)
open Sobolev (MultiIndex coordinateDirections directional)
open Graph.JetBound (finite)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {j : ℕ} {F : Space × Sphere → E}
    {s : Set Pair} {O : Set Space} {Y : Space} {p : Sphere}

/-- Postcompose a tensor with a linear map of its output space. -/
def output (L : E →L[ℝ] G) (j : ℕ) : Tensor E j →L[ℝ] Tensor G j :=
  ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => Space) E G L

theorem step_apply (A : Pair → Tensor E j) (x : Pair) (v : Fin (j+1) → Space) :
    step A x v = fderiv ℝ A x (0,v 0) (Fin.tail v) -
      ∑ i : Fin j, A x (Function.update (Fin.tail v) i (coefficients x (v 0) (v i.succ))) := by
  change _ - action E j (coefficients x (v 0)) (A x) (Fin.tail v) = _
  rw [action_apply]
  rfl

theorem joint_output (L : E →L[ℝ] G) (ho : IsOpen s)
    (hf : ContDiffOn ℝ ∞ (lift F) s) (j : ℕ) :
    EqOn (joint (L ∘ F) j) (output L j ∘ joint F j) s := by
  have hg : ContDiffOn ℝ ∞ (lift (L ∘ F)) s := L.contDiff.comp_contDiffOn hf
  induction j with
  | zero =>
    intro x _
    exact ContinuousMultilinearMap.ext fun _ => rfl
  | succ j ih =>
    intro x hx
    have hd := ((joint_smooth ho hf j).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    have hd' := ((joint_smooth ho hg j).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
    have he := ((ih.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)).trans
      ((output L j).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    apply ContinuousMultilinearMap.ext
    intro v
    change joint (L ∘ F) (j+1) x v = L (joint F (j+1) x v)
    rw [joint_step hd',joint_step hd,step_apply,step_apply,he,ih hx,map_sub,map_sum]
    rfl

theorem mixed_output (L : E →L[ℝ] G) (ho : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (lift F) (O ×ˢ ({0} : Set Space)ᶜ)) (hy : Y ∈ O)
    (γ : MultiIndex 3) (j : ℕ) (p : Sphere) :
    mixed (L ∘ F) γ j Y p = output L j (mixed F γ j Y p) := by
  let v := coordinateDirections γ
  let f := fun y => joint F j (y,p.val)
  have ht := ho.prod (isClosed_singleton (X := Space) (x := 0)).isOpen_compl
  have hs : ContDiffOn ℝ ∞ f O :=
    (joint_smooth ht hf j).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun _ h => ⟨h,ne_zero_of_mem_unit_sphere p⟩
  have hg : (fun y => joint (L ∘ F) j (y,p.val)) =ᶠ[𝓝 Y] output L j ∘ f :=
    (ho.eventually_mem hy).mono fun y h => joint_output L ht hf j
      (show (y,p.val) ∈ _ from ⟨h,ne_zero_of_mem_unit_sphere p⟩)
  have he := Sobolev.directional_eq_iteratedFDeriv ho (hs.of_le (finite v.length)) le_rfl v.get hy
  have he' := Sobolev.directional_eq_iteratedFDeriv ho
    (((output L j).contDiff.comp_contDiffOn hs).of_le (finite v.length)) le_rfl v.get hy
  rw [List.ofFn_get] at he he'
  change directional v _ Y = output L j (directional v f Y)
  rw [(Sobolev.directional_congr hg v).eq_of_nhds,he,he']
  exact DFunLike.congr_fun ((output L j).iteratedFDeriv_comp_left
    (hs.contDiffAt (ho.mem_nhds hy)) (finite v.length)) v.get

variable {ι : Type} [Fintype ι]

theorem length_components (b : Frame p) (T : Tensor (EuclideanSpace ℝ ι) j) :
    length b T = Initial.Bounds.length b
      (fun i => output (EuclideanSpace.proj (𝕜 := ℝ) i) j T) := by
  unfold length Initial.Bounds.length Initial.Coercivity.square
  apply congrArg Real.sqrt
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => EuclideanSpace.real_norm_sq_eq _

theorem euclidean {f : Space × Sphere → EuclideanSpace ℝ ι} (ho : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (lift f) (O ×ˢ ({0} : Set Space)ᶜ)) (hy : Y ∈ O)
    (γ : MultiIndex 3) (j : ℕ) (b : Frame p) :
    length b (mixed f γ j Y p) =
      Initial.Bounds.length b (fun i => directional (coordinateDirections γ)
        (fun y => Initial.Bounds.jets (fun w => f (y,w)) j p i) Y) := by
  rw [length_components]
  apply congrArg (Initial.Bounds.length b)
  funext i
  rw [← mixed_output _ ho hf hy]
  simp only [mixed,joint,scalar,Initial.Bounds.jets]
  rfl

end Curvature.Exterior.RoundJets
