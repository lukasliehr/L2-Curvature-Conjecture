import Curvature.Geometry.Current.Invariant
import Curvature.Optical.Buffer.Product
import Curvature.Optical.PhaseSlab.Coefficients

/-!
# The connection coefficients of a slice frame

For `st:fd093-1:connection`. The coefficients `(𝒜_μ)_{βγ} = g(𝐃_{e_μ}e_β,e_γ)` are smooth up to the
caps. The slice connection is the projection of 𝐃, so the components of `∇_{E_j}E_i` are entries of
`𝒜_j`, and `|∇E_i| ≤ |𝒜|` for the Hilbert--Schmidt length in any orthonormal basis of the slice.
-/

open Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Buffer.SliceFrame

open Angular (Space)
open AngularGeometry AngularGeometry.NormalSlab
open Curvature.Optical.PhaseSlab (smooth_coefficient covE covE_projection covE_slice nabla)

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    {D : NormalSlab J Space M} (F : SliceFrame D) {p : ℝ × M}

/-- The frame vectors at one point as a basis. -/
theorem exists_basis_at (hp : p.1 ∈ J.carrier) : ∃ c : Basis (Fin 3) ℝ Space,
    (∀ i, c i = F.E i p) ∧ Observer.OrthoFrame (D.slice p).toBilinForm c := by
  have hl : LinearIndependent ℝ fun i => F.E i p := by
    refine Fintype.linearIndependent_iff.mpr fun a ha j => ?_
    have h := congrArg (fun v => D.slice p v (F.E j p)) ha
    simpa only [map_sum,map_smul,sum_apply,smul_apply,
      F.ortho p hp,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      map_zero,zero_apply] using h
  let c := basisOfLinearIndependentOfCardEqFinrank hl (by simp)
  have hc : ∀ i, c i = F.E i p := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) i
  refine ⟨c,hc,fun i j => ?_⟩
  rw [hc,hc]
  exact F.ortho p hp i j

variable [IsManifold 𝓘(ℝ,Space) ∞ M]

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem vec_smooth (β : Fin 4) : SmoothVector J (F.vec β) := by
  refine Fin.cases D.smooth_T (fun i => ?_) β
  exact F.smooth i

/-- The connection coefficients are smooth up to the included endpoints. -/
theorem conn_smooth (μ β γ : Fin 4) : SmoothFunction J Space (F.conn μ β γ) :=
  smooth_coefficient (F.vec_smooth β) (F.vec_smooth μ) (F.vec_smooth γ)

/-- The components of `∇_{E_j}E_i` in the frame are entries of `𝒜_j`. -/
theorem nabla_component (hp : p.1 ∈ J.carrier) (i j k : Fin 3) :
    D.slice p (nabla D hp (fun x => F.E i (p.1,x)) p.2 (F.E j p)) (F.E k p) =
      F.conn j.succ i.succ k.succ p := by
  rw [← covE_slice D hp (F.smooth i)]
  have h1 := covE_projection D hp (F.E i) ((0:ℝ),F.E j p)
  have h2 : D.metric p (D.T p) ((0:ℝ),F.E k p) = 0 := by
    rw [D.metric_apply]
    change -(D.n p)^2 * _ * 0 + D.h p.1 p.2 0 _ = 0
    rw [mul_zero,map_zero,zero_apply,add_zero]
  have h3 : D.metric p ((0:ℝ),covE D p (F.E i) ((0:ℝ),F.E j p)) ((0:ℝ),F.E k p) =
      D.slice p (covE D p (F.E i) ((0:ℝ),F.E j p)) (F.E k p) := by
    rw [D.metric_apply]
    change -(D.n p)^2 * 0 * 0 + _ = _
    rw [mul_zero,zero_add]
    rfl
  rw [← h3,h1,map_add,map_smul,add_apply,smul_apply,h2,smul_zero,add_zero]
  rfl

/-- The squared Hilbert--Schmidt length of `v ↦ ∇_v E_i`, in any orthonormal basis, is the sum of
the squares of the entries `(𝒜_j)_{ik}`. -/
theorem nabla_square (hp : p.1 ∈ J.carrier) (i : Fin 3) {b : Basis (Fin 3) ℝ Space}
    (hb : Observer.OrthoFrame (D.slice p).toBilinForm b) :
    ∑ j, D.slice p (nabla D hp (fun x => F.E i (p.1,x)) p.2 (b j))
      (nabla D hp (fun x => F.E i (p.1,x)) p.2 (b j)) =
      ∑ j : Fin 3, ∑ k : Fin 3, F.conn j.succ i.succ k.succ p^2 := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  set N : Space →L[ℝ] Space := nabla D hp (fun x => F.E i (p.1,x)) p.2 with hN
  let L : Space →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v => WithLp.toLp 2 fun k => D.slice p (N v) (c k)
      map_add' := fun v w => by
        ext k
        simp only [map_add,add_apply,PiLp.add_apply]
      map_smul' := fun a v => by
        ext k
        simp only [map_smul,smul_apply,PiLp.smul_apply,RingHom.id_apply] }
  have h1 (v : Space) : D.slice p v v = ∑ k, D.slice p v (c k)^2 :=
    (ho.squared v).trans (Finset.sum_congr rfl fun k _ => congrArg (·^2) (ho.coord v k).symm)
  have h2 (v : Space) : D.slice p (N v) (N v) = ‖L v‖^2 := by
    rw [h1,EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => (sq_abs _).symm
  simp only [h2]
  rw [Current.norm_sum_invariant hb ho L]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h2,h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc,hc,hN,F.nabla_component hp]

/-- `∑_i |∇E_i|² ≤ |𝒜|²` for the Hilbert--Schmidt lengths in the slice metric. -/
theorem nabla_sum_le (hp : p.1 ∈ J.carrier) {b : Basis (Fin 3) ℝ Space}
    (hb : Observer.OrthoFrame (D.slice p).toBilinForm b) :
    ∑ i, ∑ j, D.slice p (nabla D hp (fun x => F.E i (p.1,x)) p.2 (b j))
      (nabla D hp (fun x => F.E i (p.1,x)) p.2 (b j)) ≤ size F.spatial p^2 := by
  have h0 : 0 ≤ ∑ I, F.spatial I p^2 := Finset.sum_nonneg fun I _ => sq_nonneg _
  rw [size,Real.sq_sqrt h0,Finset.sum_congr rfl fun i _ => F.nabla_square hp i hb,
    Finset.sum_comm,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Fintype.sum_prod_type,Fin.sum_univ_succ (n := 3)]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun γ _ => sq_nonneg _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fin.sum_univ_succ (n := 3)]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- `|∇E_i| ≤ |𝒜|` for the Hilbert--Schmidt length of `v ↦ ∇_v E_i` in the slice metric. -/
theorem nabla_le (hp : p.1 ∈ J.carrier) (i : Fin 3) {b : Basis (Fin 3) ℝ Space}
    (hb : Observer.OrthoFrame (D.slice p).toBilinForm b) :
    √(∑ j, D.slice p (nabla D hp (fun x => F.E i (p.1,x)) p.2 (b j))
      (nabla D hp (fun x => F.E i (p.1,x)) p.2 (b j))) ≤ size F.spatial p := by
  refine Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,le_trans ?_ (F.nabla_sum_le hp hb)⟩
  refine Finset.single_le_sum (f := fun i => ∑ j,
    D.slice p (nabla D hp (fun x => F.E i (p.1,x)) p.2 (b j))
      (nabla D hp (fun x => F.E i (p.1,x)) p.2 (b j))) (fun i _ => ?_) (Finset.mem_univ i)
  rw [F.nabla_square hp i hb]
  positivity

end Curvature.Optical.Buffer.SliceFrame
