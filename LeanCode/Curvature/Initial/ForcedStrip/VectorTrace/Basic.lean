import Curvature.Initial.ForcedStrip
import Curvature.Initial.ForcedStrip.Trace

/-!
# The vector estimate on a graph

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Realize the
three types of ambient tensors on the same Cartesian axes as in (S3).
The constant value on the incoming collar is subtracted only from the
Cartesian components in the horizontal norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form Mat)
open Continuity (frame)
open Norms (horizontal timeSup leafH stripLp stripSup mixedComponents mixedLp magnitude)
open Phase (coordinate)
open Sobolev (axis)

def covTwo (A : AmbientTensor 0 2) : Chart.Form Ambient :=
  form (Matrix.of fun i j => A (Fin.elim0,![i,j]))

def endo (B : AmbientTensor 1 1) : Ambient →L[ℝ] Ambient :=
  euclideanOperator (Matrix.of fun i j => B (![i],![j]))

def covOne (m : AmbientTensor 0 1) : Ambient →L[ℝ] ℝ :=
  ∑ i : Fin 3, m (Fin.elim0,![i]) • EuclideanSpace.proj i

def sharp (G : Mat 3) (A : AmbientTensor 0 2) : Ambient →L[ℝ] Ambient :=
  (form G).inverse.comp (covTwo A)

theorem covTwo_axis (A : AmbientTensor 0 2) (i j : Fin 3) :
    covTwo A (axis i) (axis j) = A (Fin.elim0,![i,j]) :=
  RicciCoordinates.form_axis (Matrix.of fun i j => A (Fin.elim0,![i,j])) i j

theorem endo_axis (B : AmbientTensor 1 1) (i j : Fin 3) :
    endo B (axis j) i = B (![i],![j]) := by
  simp [endo,euclideanOperator_apply,axis]

theorem covOne_axis (m : AmbientTensor 0 1) (i : Fin 3) :
    covOne m (axis i) = m (Fin.elim0,![i]) := by
  simp [covOne,axis,mul_ite]

theorem sharp_pair {G : Mat 3} (h : G.PosDef) (A : AmbientTensor 0 2) (u v : Ambient) :
    form G (sharp G A u) v = covTwo A u v := by
  rw [sharp,ContinuousLinearMap.comp_apply,
    (RicciCoordinates.form_invertible h.det_pos.ne').self_apply_inverse]

def covTwoL : AmbientTensor 0 2 →L[ℝ] Chart.Form Ambient :=
  LinearMap.toContinuousLinearMap {
    toFun := covTwo
    map_add' A B := by
      ext x y
      simp [covTwo,RicciCoordinates.form_apply,add_mul,Finset.sum_add_distrib]
    map_smul' c A := by
      ext x y
      simp [covTwo,RicciCoordinates.form_apply,mul_assoc,Finset.mul_sum] }

def covOneL : AmbientTensor 0 1 →L[ℝ] Ambient →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := covOne
    map_add' a b := by simp [covOne,add_smul,Finset.sum_add_distrib]
    map_smul' c a := by simp [covOne,mul_smul,Finset.smul_sum] }

def endoL : AmbientTensor 1 1 →L[ℝ] Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap {
    toFun := endo
    map_add' a b := by
      ext v i
      simp [endo,euclideanOperator_apply,Matrix.mulVec,dotProduct,add_mul,Finset.sum_add_distrib]
    map_smul' c a := by
      ext v i
      simp [endo,euclideanOperator_apply,Matrix.mulVec,dotProduct,mul_assoc,Finset.mul_sum] }

@[simp] theorem covTwoL_apply (A : AmbientTensor 0 2) : covTwoL A = covTwo A := rfl
@[simp] theorem covOneL_apply (a : AmbientTensor 0 1) : covOneL a = covOne a := rfl
@[simp] theorem endoL_apply (B : AmbientTensor 1 1) : endoL B = endo B := rfl

variable (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (T : Ambient → AmbientTensor 0 2) (B : Ambient → AmbientTensor 1 1) (c : Ambient)

def trace (x : Ambient) :=
  ∑ i, covTwo (T x) (frame (g x) i) (frame (g x) i)

def normalForm (x : Ambient) : AmbientTensor 0 1 :=
  WithLp.toLp 2 fun I => covTwo (T x) (F.N g w x) (axis (I.2 0))

theorem normalForm_apply (x v : Ambient) :
    covOne (normalForm F g w T x) v = covTwo (T x) (F.N g w x) v := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  conv_rhs => rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,covOne_axis]
  rfl

def J (x Y : Ambient) := sharp (g x) (F.tensorD g w T x Y)

def M := horizontal F w 2 2 (coordinate (V - fun _ => c)) +
  ∑ j : Fin 3, timeSup (fun s => leafH F w s (5/4) (coordinate (V - fun _ => c) j))

def cost (CL : ℝ) : ℝ := 1 + (Sobolev.embeddingConstant 2 (5/4)).toReal + 16 * CL

def K (ε : ℝ) :=
  stripLp F g w 2 (Low.vectorSize g (F.dP g w (trace g T))) +
  stripLp F g w 2 (F.tensorPLength g w (normalForm F g w T)) +
  stripLp F g w 2 (F.tensorPLength g w B) +
  mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w V)) +
  ENNReal.ofReal ε * (‖c‖ₑ + mixedLp F g w 2 4 (magnitude g (normalForm F g w T)) +
    mixedLp F g w 2 4 (magnitude g B))

def resultSize :=
  stripLp F g w 2 (F.tensorPLength g w T) + stripLp F g w 2 (F.vectorPPLength g w V) +
  horizontal F w 2 2 (coordinate (V - fun _ => c)) +
  horizontal F w ⊤ (5/4) (coordinate (V - fun _ => c)) +
  stripSup F w (fun x => ‖V x - c‖)

/-- The differential identity constrains only tangent arguments. -/
structure Fields (ε : ℝ) : Prop where
  regular : Regular (F.S w) V
  tensor : Regular (F.S w) T
  operator : Regular (F.S w) B
  symmetric : ∀ x ∈ F.S w, ∀ v z, covTwo (T x) v z = covTwo (T x) z v
  incoming : ∀ x ∈ collar w, V x = c
  path : ∀ i, F.C1Path w (coordinate (V - fun _ => c) i)
  tangent : ∀ x ∈ F.S w, ∀ v, F.du w x v = 0 →
    F.vectorD g w V x v = sharp (g x) (T x) v + endo (B x) v
  finite : K F g w V T B c ε < ⊤

end Curvature.Initial.ForcedStrip.VectorTrace
