import Curvature.Cartan.CurvatureSign.Insert
import Curvature.Tensor.Commutation

/-!
# Commuting ambient coordinate derivatives

The two directions may point through a boundary face. Work on one
common open extension domain in the ambient model. The correction
from differentiating the inner direction is symmetric, and the two
ordinary second derivatives agree.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Cap

open Chart Tensor

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {U : Set E} {x : E}
    {A : E → Entries ι r s} {G : E → Form E}

def seconds (A : E → Entries ι r s) (x u v : E) : Entries ι r s :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ (fun y => A y i j)) x u v

theorem plug_advance (b : Basis ι ℝ E) (G : E → Form E) (A : E → Entries ι r s)
    (x v : E) :
    plug (coord b v) (advance b G A x) = corrected b G A x v := by
  ext i j
  let L := Cap.directionForm b G A x i j
  have hh := congrArg L (b.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  simpa only [plug,coord,advance,Matrix.of_apply,Fin.cons_zero,Fin.tail_cons,
    Module.Basis.dualBasis_apply] using! hh

omit [Fintype ι] [DecidableEq ι] in
theorem partials_jet (hA : SmoothArray A U) (ho : IsOpen U) (hx : x ∈ U)
    {c : ℝ → E} {u : E} (hc : HasDerivAt c u 0) (he : c 0 = x) (v : E) :
    MatrixJet (fun t => partials A (c t) v) (partials A x v) (seconds A x u v) := by
  refine ⟨by rw [he],fun i j => ?_⟩
  have hn := ho.mem_nhds (show c 0 ∈ U by rwa [he])
  have hd := ((((hA i j).fderiv_of_isOpen ho (m := ∞) (by simp)).contDiffAt hn).differentiableAt
    (by simp)).hasFDerivAt
  have hh := (hasFDerivAt_eval hd v).comp_hasDerivAt 0 hc
  rw [he] at hh
  exact hh

variable [FiniteDimensional ℝ E]

theorem partials_corrected (b : Basis ι ℝ E) (hG : IsMetricOn G U) (hx : x ∈ U)
    (hA : SmoothArray A U) (u v : E) :
    let d := frameMatrix b (fderiv ℝ (christoffel G) x u v)
    let L := frameMatrix b (christoffel G x v)
    let P := partials A x u
    partials (fun y => corrected b G A y v) x u = seconds A x u v +
      (infinitesimal r d * A x + infinitesimal r L * P) -
      (P * infinitesimal s L + A x * infinitesimal s d) := by
  letI := FiniteDimensional.complete ℝ E
  let c (t : ℝ) := x + t • u
  have hc : HasDerivAt c u 0 := by
    simpa [c] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
  have he : c 0 = x := by simp [c]
  have hn := hG.isOpen.mem_nhds hx
  have hΓ : MatrixJet (fun t => frameMatrix b (christoffel G (c t) v))
      (frameMatrix b (christoffel G x v)) (frameMatrix b (fderiv ℝ (christoffel G) x u v)) := by
    refine ⟨by rw [he],fun i j => ?_⟩
    have hd := ((hG.smooth_christoffel.contDiffAt
      (hG.isOpen.mem_nhds (show c 0 ∈ U by rwa [he]))).differentiableAt (by simp)).hasFDerivAt
    have h := (hasFDerivAt_eval (hasFDerivAt_eval hd v) (b j)).comp_hasDerivAt 0 hc
    rw [he] at h
    simp only [frameMatrix_apply]
    exact (b.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h
  have ht := hΓ.connection (curve_jet hA hn hc he) (partials_jet hA hG.isOpen hx hc he v)
  have hs : SmoothArray (fun y => corrected b G A y v) U := by
    have eq : (fun y => corrected b G A y v) =
        inserted b (fun _ => v) (advance b G A) := funext fun y => (plug_advance b G A y v).symm
    rw [eq]
    exact smooth_inserted b contDiffOn_const (hA.advance hG b)
  exact ((curve_jet hs hn hc he).unique ht (.of_forall fun _ => rfl)).2

theorem second_insert (b : Basis ι ℝ E) (hG : IsMetricOn G U) (hx : x ∈ U)
    (hA : SmoothArray A U) (u v : E) :
    plug (coord b v) (corrected b G (advance b G A) x u) =
      corrected b G (fun y => corrected b G A y v) x u -
      corrected b G A x (christoffel G x u v) := by
  have he := corrected_inserted b G (contDiffOn_const (c := v)) (hA.advance hG b)
    (hG.isOpen.mem_nhds hx) u
  have hi : inserted b (fun _ => v) (advance b G A) = fun y => corrected b G A y v :=
    funext fun y => plug_advance b G A y v
  rw [hi,(hasFDerivAt_const (𝕜 := ℝ) v x).fderiv,zero_apply,zero_add,plug_advance] at he
  exact eq_sub_of_add_eq' he.symm

theorem exchange (b : Basis ι ℝ E) (hG : IsMetricOn G U) (hx : x ∈ U)
    (hA : SmoothArray A U) (u v : E) :
    plug (coord b v) (corrected b G (advance b G A) x u) -
    plug (coord b u) (corrected b G (advance b G A) x v) =
      curvatureAction (frameMatrix b (curvatureOp (christoffel G) x u v)) (A x) := by
  have hh : seconds A x v u = seconds A x u v :=
    Matrix.ext fun i j => ((hA i j).contDiffAt (hG.isOpen.mem_nhds hx)).isSymmSndFDerivAt
      (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) |>.eq v u
  let L := christoffel G
  have he : curvatureOp L x u v =
      (fderiv ℝ L x u v - fderiv ℝ L x v u) +
        ((L x u).comp (L x v) - (L x v).comp (L x u)) := by
    ext w
    simp only [curvatureOp_apply,add_apply,sub_apply,ContinuousLinearMap.comp_apply]
    abel
  rw [second_insert b hG hx hA,second_insert b hG hx hA,hG.christoffel_symm hx u v,
    sub_sub_sub_cancel_right]
  conv_lhs => lhs; rw [corrected]
  conv_lhs => rhs; rw [corrected]
  rw [partials_corrected b hG hx hA,partials_corrected b hG hx hA,hh,
    he,frameMatrix_add,frameMatrix_sub,frameMatrix_sub,frameMatrix_comp,frameMatrix_comp]
  exact covar_commutator _ _ _ _ _ _ _ _

end Curvature.Cap
