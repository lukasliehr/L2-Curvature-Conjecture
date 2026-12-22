import Curvature.Optical.Massive.Data.List
import Curvature.Optical.Massive.Data.TraceFree
import Curvature.Optical.ParallelFrame.Algebra

/-!
# Symmetric trace-free subbundle

Construct the parallel projection in the full order-(0,2) list.
Its pullback to actual tensors has the intrinsic trace-subtraction
formula on every pair of tangent vectors.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sharp.Frame (Leaf ListSpace Word components)

variable {K : ℝ} (L : Leaf K)

local notation "Pair" => Ambient (fun _ : Unit => 0) (fun _ => 2)

def projectSTF : Pair →L[ℝ] Pair :=
  LinearMap.toContinuousLinearMap {
    toFun u := WithLp.toLp 2 fun i => stfProject ℝ (u i)
    map_add' u v := PiLp.ext fun i => map_add (stfProject ℝ) (u i) (v i)
    map_smul' c u := PiLp.ext fun i => map_smul (stfProject ℝ) c (u i) }

def Projection.traceFree : Projection L (fun _ : Unit => 0) (fun _ => 2) where
  P _ := projectSTF
  smooth := contDiff_const
  idem _ u := PiLp.ext fun i => stfProject_idem ℝ (u i)
  symm _ u v := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => stfProject_symm ℝ (u i) (v i)
  parallel u hu x v := PiLp.ext fun i =>
    stf_derivative L ((contDiff_piLp 2).mp hu i) x v

theorem Projection.mem_traceFree (x : X) (u : Pair) :
    u ∈ (traceFree L).fibre x ↔ u () ∈ stf ℝ := by
  rw [mem]
  constructor
  · intro h
    rw [← h]
    exact stfProject_mem ℝ _
  · intro h
    exact PiLp.ext fun i => by cases i; exact stfProject_fixed ℝ h

theorem stf_component (x : X) (F : Tensor X 0 2) (i j : Fin 2) :
    components (L.e x) 0 2 F ![i,j] = bilinear F (L.e x i) (L.e x j) := by
  have he : (Fin.append (Fin.elim0 : Word 0) ![i,j] : Word 2) = ![i,j] := by
    funext k
    fin_cases k <;> rfl
  rw [← he,Sharp.Frame.components_append,ParallelFrame.component]

def traceFreeTensor (x : X) (F : Tensor X 0 2) : Tensor X 0 2 :=
  (Projection.traceFree L).tensor x (fun _ => F) ()

theorem traceFreeTensor_frame (x : X) (F : Tensor X 0 2) (i j : Fin 2) :
    bilinear (traceFreeTensor L x F) (L.e x i) (L.e x j) =
      (bilinear F (L.e x i) (L.e x j) + bilinear F (L.e x j) (L.e x i) -
       (∑ k, bilinear F (L.e x k) (L.e x k)) * L.P.g x (L.e x i) (L.e x j)) / 2 := by
  have he := (Projection.traceFree L).tensor_frame x (fun _ => F)
  have he' : components (L.e x) 0 2 (traceFreeTensor L x F) =
      stfProject ℝ (components (L.e x) 0 2 F) := congrArg (fun u : Pair => u ()) he
  rw [← stf_component,he',stfProject_apply,L.ortho]
  simp only [stf_component]
  split <;> simp

theorem traceFreeTensor_apply (x : X) (F : Tensor X 0 2) (v w : X) :
    bilinear (traceFreeTensor L x F) v w =
      (bilinear F v w + bilinear F w v) / 2 -
      (∑ k, bilinear F (L.e x k) (L.e x k)) / 2 * L.P.g x v w := by
  let c := (∑ k, bilinear F (L.e x k) (L.e x k))
  let B : LinearMap.BilinForm ℝ X :=
    (1/2 : ℝ) • (bilinear F + (bilinear F).flip) - (c/2) • (L.P.g x).toBilinForm
  have hb (a b : X) : B a b =
      (bilinear F a b + bilinear F b a) / 2 - c / 2 * L.P.g x a b := by
    change (1/2 : ℝ) * (bilinear F a b + bilinear F b a) - c / 2 * L.P.g x a b = _
    ring
  have he : bilinear (traceFreeTensor L x F) = B := by
    apply (L.e x).ext
    intro i
    apply (L.e x).ext
    intro j
    rw [traceFreeTensor_frame,hb]
    dsimp only [c]
    ring
  rw [he,hb]

end Curvature.Optical.Massive
