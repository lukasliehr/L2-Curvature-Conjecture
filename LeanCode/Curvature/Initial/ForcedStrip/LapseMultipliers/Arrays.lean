import Curvature.Initial.ForcedStrip.Volume

/-!
# Scalar and vector arrays on the closed strip

For `st:initial-angular:lapse-multipliers`, the trace assumption acts
on Cartesian tensors. The rank-one array of a vector has exactly its
geometric length and the connection acts in its single upper slot.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.LapseMultipliers
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat)
open Continuity (length frame)
open Sobolev (sum_coord_axis axis)

def scalar : ℝ →L[ℝ] AmbientTensor 0 0 :=
  LinearMap.toContinuousLinearMap {
    toFun a := WithLp.toLp 2 fun _ => a
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def vector : Ambient →L[ℝ] AmbientTensor 1 0 :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun i => v (i.1 0)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def vectorIndex : Slot 1 0 ≃ Fin 3 where
  toFun i := i.1 0
  invFun j := (fun _ => j,Fin.elim0)
  left_inv i := Prod.ext (funext fun j => by fin_cases j; rfl) (Subsingleton.elim _ _)
  right_inv _ := rfl

theorem scalar_length (G : Mat 3) (a : ℝ) : Norms.length G (scalar a) = |a| := by
  have he : Norms.change (Norms.dual G) (Continuity.invRoot G) (scalar a) = scalar a := by
    ext i
    simp [Norms.change_apply,Norms.matrix_apply,Fintype.sum_subsingleton _ i]
  rw [Norms.length,he,EuclideanSpace.norm_eq]
  rw [Fintype.sum_subsingleton _ ((Fin.elim0,Fin.elim0) : Slot 0 0)]
  change √(‖a‖ ^ 2) = _
  rw [Real.sqrt_sq (norm_nonneg _),Real.norm_eq_abs]

theorem length_sq {G : Mat 3} (hp : G.PosDef) (v : Ambient) :
    length G v ^ 2 = form G v v := by
  rw [length,Real.sq_sqrt]
  by_cases hv : v = 0
  · simp [hv]
  exact (Parabolic.Graph.form_positive hp hv).le

theorem vector_length {G : Mat 3} (hp : G.PosDef) (v : Ambient) :
    Norms.length G (vector v) = length G v := by
  apply (sq_eq_sq₀ (Norms.length_nonneg _ _) (show 0 ≤ length G v from Real.sqrt_nonneg _)).mp
  rw [Norms.length_sq hp,length_sq hp,Parabolic.Graph.form_dot]
  simp only [dotProduct,Matrix.mulVec]
  refine Fintype.sum_equiv vectorIndex _ _ fun i => congrArg (v (i.1 0) * ·) ?_
  refine Fintype.sum_equiv vectorIndex _ _ fun j => ?_
  rw [Norms.matrix_apply]
  simp [vectorIndex]
  exact Or.inl rfl

private theorem connection (L : Ambient →L[ℝ] Ambient) (v : Ambient) (i : Fin 3) :
    ∑ j, Tensor.frameMatrix (RicciCoordinates.basis 3) L i j * v j = L v i := by
  have he := congrArg (fun u => (EuclideanSpace.proj i : Ambient →L[ℝ] ℝ) (L u))
    (sum_coord_axis v)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Tensor.frameMatrix_apply,Module.Basis.dualBasis_apply,RicciCoordinates.basis_repr,
    RicciCoordinates.basis_apply,mul_comm]
  rfl

variable {F : Phase} {g : Field} {w : Sphere} {x : Ambient}

private theorem push {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Ambient → E}
    (L : E →L[ℝ] G) (hf : DifferentiableWithinAt ℝ f (F.S w) x)
    (hx : x ∈ F.S w) (u : Ambient) :
    fderivWithin ℝ (L ∘ f) (F.S w) x u = L (fderivWithin ℝ f (F.S w) x u) :=
  DFunLike.congr_fun ((L.hasFDerivAt.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt).fderivWithin
    (F.unique w x hx)) u

theorem scalar_deriv {f : Ambient → ℝ} (hf : Regular (F.S w) f)
    (hx : x ∈ F.S w) (u : Ambient) :
    F.tensorD g w (scalar ∘ f) x u = scalar (fderivWithin ℝ f (F.S w) x u) := by
  ext i
  rw [Phase.tensorD,push scalar (hf.smooth.differentiableOn (by simp) _ hx) hx]
  simp [array,Tensor.covar_apply,entries]

theorem vector_deriv {V : Ambient → Ambient} (hV : Regular (F.S w) V)
    (hx : x ∈ F.S w) (u : Ambient) :
    F.tensorD g w (vector ∘ V) x u = vector (F.vectorD g w V x u) := by
  ext i
  rw [Phase.tensorD,push vector (hV.smooth.differentiableOn (by simp) _ hx) hx]
  simp only [array,WithLp.ofLp_toLp,Tensor.covar_apply,entries,Matrix.of_apply,Fin.sum_univ_one,
    Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  have hv (z : Ambient) (j : Slot 1 0) : vector z j = z (j.1 0) := rfl
  simp only [Function.comp_apply,hv,Function.update_self,connection]
  rfl

theorem vector_energy (hp : ∀ x, (g x).PosDef) {V : Ambient → Ambient}
    (hV : Regular (F.S w) V) :
    F.energy g w (vector ∘ V) = Norms.stripLp F g w 2 (Low.vectorSize g V) +
      Norms.stripLp F g w 2 (F.vectorDLength g w V) := by
  refine congrArg₂ (· + ·) (eLpNorm_congr_ae (.of_forall fun x => vector_length (hp x) _))
    (eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_mem (μ := Continuity.dV g) (Volume.closed w F).measurableSet]
    with x hx
  simp only [Phase.tensorDLength,Phase.vectorDLength,vector_deriv hV hx,vector_length (hp x)]

end Curvature.Initial.ForcedStrip.LapseMultipliers
