import Curvature.Geometry.OpticalBasic.LocalMetric
import Curvature.Geometry.OpticalBasic.Pairing

/-!
# Screen projection and the tensor metric product rule

The projection is self-adjoint in every covariant slot. When the
undifferentiated factor already annihilates the complementary plane,
one can project the differentiated factor without changing the
contraction. This includes rank zero.
-/

open Filter Module Set IsManifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Tensor

namespace Screen.Valid

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Screen V} (h : s.Valid) {q : ℕ}

include h

omit [FiniteDimensional ℝ V] in
theorem inverse_proj (a : Dual ℝ V) :
    s.flat.symm (a.comp s.proj) = s.proj (s.flat.symm a) := by
  apply s.flat.injective
  rw [LinearEquiv.apply_symm_apply]
  ext v
  rw [LinearMap.comp_apply,h.proj_formula (s.flat.symm a),LinearEquiv.apply_symm_apply,
    map_sub,map_add,map_smul,map_smul,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,LinearEquiv.apply_symm_apply,
    s.proj_apply,map_sub,map_add,map_smul,map_smul]
  simp only [smul_eq_mul,mul_comm]

theorem adjoint (F G : Tensor V 0 q) :
    metricPair s.flat 0 q (s.projectForm q F) G =
      metricPair s.flat 0 q F (s.projectForm q G) := by
  induction F using Tensor.induction (finBasis ℝ V) with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul c a ha => simp only [map_smul,LinearMap.smul_apply,ha]
  | elem v a =>
    induction G using Tensor.induction (finBasis ℝ V) with
    | zero => simp
    | add c d hc hd => simp only [map_add,hc,hd]
    | smul c d hd => simp only [map_smul,hd]
    | elem w b =>
      simp only [projectForm,pull_elementary,metricPair_elementary,
        LinearMap.comp_apply,h.inverse_proj,Finset.univ_eq_empty (α := Fin 0),Finset.prod_empty]

theorem left {G : Tensor V 0 q} (F : Tensor V 0 q) (he : s.projectForm q G = G) :
    metricPair s.flat 0 q (s.projectForm q (s.projectForm q F)) (s.projectForm q G) =
      metricPair s.flat 0 q F G := by
  rw [h.projectForm_projectForm,he,h.adjoint,he]

theorem right {F : Tensor V 0 q} (G : Tensor V 0 q) (he : s.projectForm q F = F) :
    metricPair s.flat 0 q (s.projectForm q F) (s.projectForm q (s.projectForm q G)) =
      metricPair s.flat 0 q F G := by
  rw [h.projectForm_projectForm,he,← h.adjoint,he]

end Screen.Valid

namespace ScreenField

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {q : ℕ} {F G : Field E M 0 q} {p : M}

theorem pair_left (hG : s.IsForm b G) (hp : p ∈ U) (Z : TangentField E M) (F : Field E M 0 q) :
    s.pair (s.derivative b Z F) G p =
      metricPair (hg.flat p) 0 q (covAlong b hg Z F p) (G p) := by
  letI := tangent_finite 𝓘(ℝ,E) p
  exact (s.validAt hp).left (covAlong b hg Z F p) (G := G p) (hG.2 p hp)

theorem pair_right (hF : s.IsForm b F) (hp : p ∈ U) (Z : TangentField E M) (G : Field E M 0 q) :
    s.pair F (s.derivative b Z G) p =
      metricPair (hg.flat p) 0 q (F p) (covAlong b hg Z G p) := by
  letI := tangent_finite 𝓘(ℝ,E) p
  exact (s.validAt hp).right (covAlong b hg Z G p) (F := F p) (hF.2 p hp)

theorem pair_symm (hp : p ∈ U) (F G : Field E M 0 q) : s.pair F G p = s.pair G F p := by
  letI := tangent_finite 𝓘(ℝ,E) p
  obtain ⟨e,he⟩ := (s.validAt hp).ortho
  exact ((s.validAt hp).pair_ortho he (F p) (G p)).trans
    ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
      ((s.validAt hp).pair_ortho he (G p) (F p)).symm)

theorem tensor_pair (hF : s.IsForm b F) (hG : s.IsForm b G) (hp : p ∈ U)
    (Z : TangentField E M) :
    Curvature.act Z (s.pair F G) p =
      s.pair (s.derivative b Z F) G p + s.pair F (s.derivative b Z G) p := by
  have he : s.pair F G =ᶠ[𝓝 p] fun x => metricPair (hg.flat x) 0 q (F x) (G x) := by
    filter_upwards [s.isOpen.eventually_mem hp] with x hx
    rw [pair,hF.2 x hx,hG.2 x hx]
  rw [s.pair_left hG hp,s.pair_right hF hp,← act_metricPair_on hg Z s.isOpen hp hF.1 hG.1]
  exact DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))) (Z p)

theorem tensor_norm (hF : s.IsForm b F) (hp : p ∈ U) (Z : TangentField E M) :
    Curvature.act Z (s.normSq F) p = 2 * s.pair (s.derivative b Z F) F p := by
  rw [normSq,s.tensor_pair hF hF hp,s.pair_symm hp F,two_mul]

end ScreenField
end Curvature.Optical
