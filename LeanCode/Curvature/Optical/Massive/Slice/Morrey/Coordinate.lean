import Curvature.Optical.Massive.Slice.Morrey.Product

/-!
# Recovering chart derivatives from the covariant gradient

For `st:a16-massive:slice`, the weak gradient has its added
covector first. Invert the frame in that slot and subtract the
rotation of the original slots. The cutoff derivative contributes
one additional tensor product.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice.Morrey

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis HasWeakGradient)
open Sobolev.VectorDistribution (L1Loc)
open Graph.Perturbation (frame_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W] {D : Block W}
    {C₀ h η : ℝ} {P : Small C₀ h η} {F u : Hs 1 2 W} {G : L2Class 2 (Gradient 2 W)}
    {θ : X → ℝ} {v : Hs (1/2) 2 (Gradient 2 W)}

theorem GradientEq.closed [FiniteDimensional ℂ W] {C : ℝ} (M : Graph.Models D P C)
    (hd : D.Clifford) (U : D.gradGraph P.toPlane) :
    GradientEq D P.toPlane (M.lift hd U) (Graph.read P (D.gradient₁ P.toPlane U)) := by
  intro φ i
  have he (z : Area P.toPlane (Gradient 2 W)) :
      L1Loc.ofFunction ℂ ((Lp.memLp (Graph.read P z)).locallyIntegrable (by norm_num)) =
        localClass P.leaf z :=
    L1Loc.ext ((L1Loc.repr_ofFunction ℂ _).trans
      ((Graph.read_ae P z).trans (localClass_ae P.leaf z).symm))
  have hv : Graph.write P zero_le_one (M.lift hd U) = D.include₁ P.toPlane U :=
    M.readOne_value hd U
  rw [he,← Graph.write_local P,hv]
  exact M.gradient_test hd U φ i

omit [InnerProductSpace ℂ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W] in
theorem recover (P : Small C₀ h η) (x : X) (Y : Fin 2 → W) (i : Fin 2) :
    (∑ a, P.inverseFrame x a i • ∑ j, P.e x a j • Y j) = Y i := by
  have hm (j : Fin 2) :
      ∑ a, P.inverseFrame x a i * P.e x a j = if j = i then 1 else 0 := by
    conv_rhs => rw [← Matrix.one_apply (α := ℝ),← P.frame_inverse x]
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [frame_apply,mul_comm]
  simp only [Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hm,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

theorem GradientEq.recover (H : GradientEq D P.toPlane F G)
    {g : L2Class 2 (Gradient 2 W)} (hg : HasWeakGradient ⊤ (value zero_le_one F) g) :
    ∀ᵐ x ∂volume, ∀ i, g x i =
      (∑ a, P.inverseFrame x a i • G x a) - P.Γ x i • D.S (value zero_le_one F x) := by
  filter_upwards [ae_all_iff.mpr (H.row hg)] with x hx
  intro i
  have he (a : Fin 2) : G x a = ∑ j, P.e x a j •
      (g x j + P.Γ x j • D.S (value zero_le_one F x)) := by
    rw [hx,P.spin_expand]
    simp only [smul_add,Finset.sum_add_distrib,Finset.sum_smul,mul_smul]
  simp only [he]
  rw [Morrey.recover P x (fun j => g x j + P.Γ x j • D.S (value zero_le_one F x)),add_sub_cancel_right]

theorem GradientEq.coordinate (H : GradientEq D P.toPlane F G) (hθ : ContDiff ℝ ∞ θ)
    (hu : ⇑(value zero_le_one u) =ᵐ[volume] fun x => θ x • value zero_le_one F x)
    (hv : ⇑(value (by norm_num) v) =ᵐ[volume] fun x => θ x • G x)
    {g : L2Class 2 (Gradient 2 W)} (hg : HasWeakGradient ⊤ (value zero_le_one u) g) :
    ∀ᵐ x ∂volume, ∀ i, g x i = fderiv ℝ θ x (axis i) • value zero_le_one F x +
      (∑ a, P.inverseFrame x a i • value (by norm_num) v x a) -
        P.Γ x i • D.S (value zero_le_one u x) := by
  obtain ⟨f,hf,_⟩ := weak_gradient F
  have hh : HasWeakGradient ⊤ (fun x => θ x • value zero_le_one F x) g :=
    ⟨hg.1.congr (ae_restrict_of_ae hu),fun i =>
      (hg.2 i).congr (ae_restrict_of_ae hu) EventuallyEq.rfl⟩
  have he := hh.unique (hf.mul_cutoff hθ.contDiffOn)
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he
  filter_upwards [he,H.recover hf,hu,hv] with x hx hy hz ht
  intro i
  rw [hx,hz,ht]
  change θ x • f x i + _ = _
  rw [hy,smul_sub,Finset.smul_sum,D.S.map_smul_of_tower,smul_comm (θ x) (P.Γ x i)]
  simp only [PiLp.smul_apply,smul_comm (θ x)]
  abel

end Curvature.Optical.Massive.Slice.Morrey
