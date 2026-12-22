import Curvature.Initial.SmoothProfile.Fields

/-!
# Round slots of the state and of its flat background

The same Cartesian arrays as in the packet hypotheses control
each angular slot and its mixed derivative.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open AngularChain (d)
open Elliptic.CZ (matrixArray)
abbrev AngularEntries := EuclideanSpace ℝ (Fin 2 × Fin 3)

def row (i : Fin 2) : AngularEntries →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 fun j => v (i,j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem row_le (i : Fin 2) (v : AngularEntries) : ‖row i v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun a => ∑ j : Fin 3, v (a,j)^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem angular_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (w : Sphere) (v : planeAt w) : d (fun _ => c) w v = 0 := by
  simp [d,Function.comp_def]

theorem angular_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Sphere → E} {w : Sphere} (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ f w)
    (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ g w) (v : planeAt w) :
    d (fun z => f z - g z) w v = d f w v - d g w v :=
  DFunLike.congr_fun (((AngularChain.extension hf).differentiableAt (by simp)).hasFDerivAt.sub
    ((AngularChain.extension hg).differentiableAt (by simp)).hasFDerivAt).fderiv v.val

variable {P : Parameters} {ε : ℝ} (D : Input P ε) (w : Sphere) (x : Space) (i : Fin 2)

theorem Y₀_components :
    direction (Y₀ w i) = (frame w i).val ∧ metric (Y₀ w i) = 0 ∧
    lapse (Y₀ w i) = 0 ∧ normal (Y₀ w i) = (frame w i).val := by
  simp only [Y₀,proj_angular _ (flat_smooth w)]
  exact ⟨angular_id ..,angular_const (matrixArray (1 : Einstein.Mat 3)) w _,
    angular_const (1:ℝ) w _,angular_id ..⟩

theorem Y₀_norm : ‖Y₀ w i‖ ≤ 2 := by
  obtain ⟨a,b,c,e⟩ := Y₀_components w i
  refine (state_norm _).trans ?_
  rw [a,b,c,e,norm_zero,norm_zero,show ‖(frame w i).val‖ = 1 from (frame w).norm_eq_one _]
  norm_num

theorem Y_components :
    direction (Y D w x i - Y₀ w i) = 0 ∧ metric (Y D w x i - Y₀ w i) = 0 ∧
    lapse (Y D w x i - Y₀ w i) = D.angularLapse w x i ∧
    normal (Y D w x i - Y₀ w i) = row i (D.angularError w x) := by
  obtain ⟨a,b,c,e⟩ := Y₀_components w i
  simp only [map_sub,a,b,c,e,sub_zero,Y,proj_angular _ (Z_angular D x w)]
  have he : normal ∘ (fun z => Z D z x) = fun z => D.graph.N z x := funext (fun z => normal_Z D z x)
  have hl : lapse ∘ (fun z => Z D z x) = fun z => D.graph.a z x := funext (fun z => lapse_Z D z x)
  rw [he,hl]
  refine ⟨sub_eq_zero.mpr (angular_id ..),angular_const (matrixArray (D.g x)) w _,rfl,?_⟩
  have hn : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (fun z => D.graph.N z x) := by
    rw [← he]
    exact normal.contDiff.contMDiff.comp (Z_angular D x)
  change _ = d (fun z => D.graph.N z x - z.val) w (frame w i)
  rw [angular_sub (hn w) (contMDiff_coe_sphere w),angular_id]

theorem Y_diff : ‖Y D w x i - Y₀ w i‖ ≤ ‖D.angularLapse w x‖ + ‖D.angularError w x‖ := by
  obtain ⟨a,b,c,e⟩ := Y_components D w x i
  refine (state_norm _).trans ?_
  rw [a,b,c,e,norm_zero,norm_zero,zero_add,zero_add]
  exact add_le_add (PiLp.norm_apply_le _ _) (row_le ..)

theorem angular_lapse_smooth : ContDiff ℝ ∞ (D.angularLapse w) :=
  (contDiff_piLp 2).mpr fun j => angular_smooth (lapse_regular D) w (frame w j)

theorem angular_error_smooth : ContDiff ℝ ∞ (D.angularError w) :=
  (contDiff_piLp 2).mpr fun j => (EuclideanSpace.proj (𝕜 := ℝ) j.2).contDiff.comp
    (angular_smooth (normal_error_regular D) w (frame w j.1))

theorem angular_lapse_off (hx : 3/2 ≤ ‖x‖) : D.angularLapse w x = 0 := by
  apply PiLp.ext
  intro j
  change d (fun z => D.graph.a z x) w (frame w j) = 0
  rw [funext (fun z => lapse_off D z x hx),angular_const]

theorem angular_error_off (hx : 3/2 ≤ ‖x‖) : D.angularError w x = 0 := by
  apply PiLp.ext
  intro j
  change d (fun z => D.normalError z x) w (frame w j.1) j.2 = 0
  rw [funext (fun z => normal_error_off D z x hx),angular_const]
  rfl

end Curvature.Initial.SmoothProfile
