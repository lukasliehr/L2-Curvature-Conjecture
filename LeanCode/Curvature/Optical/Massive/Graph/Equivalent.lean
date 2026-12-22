import Curvature.Optical.Massive.Graph.Gradient

/-!
# A common first-order graph

Lemma `st:fd110-1:graph`. Contraction sends the closed connection
graph into the closure of the operator graph. Each shift is onto by
the order-one Fourier construction. Its inverse reads every element
of the connection graph back in Fourier order one. Agreement on the
physical pivot and injectivity give the two inverse maps.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η}

theorem row_norm (hd : D.Clifford) (i : Fin 2) (u : W) : ‖D.row i u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Block.row,norm_sq_eq_re_inner (𝕜 := ℂ),hd.skew,hd.square,
    Sobolev.norm_axis,one_pow,neg_one_smul,inner_neg_right,neg_neg,
    norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem contraction_norm (hd : D.Clifford) : ‖D.A‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro g
  rw [D.expand,Fin.sum_univ_two,two_mul]
  refine (norm_add_le _ _).trans ?_
  rw [row_norm hd,row_norm hd]
  exact add_le_add (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)

local notation "V" => Area P.toPlane W
local notation "G₀" => Area P.toPlane (Gradient 2 W)
local notation "G" => D.gradGraph P.toPlane
local notation "Tc" => LinearPMap.closure (D.core P.toPlane)

def operator (D : Block W) (P : Small C₀ h η) :
    D.gradGraph P.toPlane →L[ℂ] Area P.toPlane W :=
  (D.A.compLpL 2 P.area).comp (D.gradient₁ P.toPlane)

theorem operator_graph [CompleteSpace W] (hd : D.Clifford) (u : G) :
    (D.include₁ P.toPlane u,operator D P u) ∈ (Tc).graph := by
  let L : WithLp 2 (V × G₀) →L[ℂ] V := WithLp.fstL 2 ℂ _ _
  let R : WithLp 2 (V × G₀) →L[ℂ] V :=
    (D.A.compLpL 2 P.area).comp (WithLp.sndL 2 ℂ _ _)
  have hc : IsClosed {z | (L z,R z) ∈ (Tc).graph} :=
    (hd.closable P.toPlane).closure_isClosed.preimage (L.continuous.prodMk R.continuous)
  have hu : u.val ∈ closure (D.compactGrad P.toPlane : Set _) := u.property
  refine closure_minimal ?_ hc hu
  rintro z ⟨f,hf,hk,he,hg⟩
  apply LinearPMap.le_graph_of_le (D.core P.toPlane).le_closure
  apply (D.mem_graph_core P.toPlane).mpr
  exact ⟨f,hf,hk,he,(D.A.coeFn_compLp' z.ofLp.2).trans
    (hg.mono fun _ hx => congrArg D.A hx)⟩

omit [FiniteDimensional ℂ W] in
theorem include_le (u : G) : ‖D.include₁ P.toPlane u‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u.val

theorem operator_le (hd : D.Clifford) (u : G) : ‖operator D P u‖ ≤ 2 * ‖u‖ :=
  (D.A.norm_compLp_le (D.gradient₁ P.toPlane u)).trans
    (mul_le_mul (contraction_norm hd) (WithLp.norm_snd_le _ u.val) (norm_nonneg _) (by norm_num))

variable [CompleteSpace W] (M : Models D P C) (hd : D.Clifford)

namespace Models

include M hd in
theorem selfAdjoint : IsSelfAdjoint Tc ∧ (D.core P.toPlane).adjoint = Tc ∧
    Function.Bijective (shift Tc Complex.I) ∧ Function.Bijective (shift Tc (-Complex.I)) :=
  Shift.graph (D.dense_core P.toPlane) (hd.core_formalAdjoint P.toPlane)
    (M.plus.onto hd) (M.minus.onto hd)

include hd in
theorem closure_value {z w : V} (he : (z,w) ∈ (Tc).graph) :
    write P zero_le_one (M.plus.area.symm (w + Complex.I • z)) = z := by
  have ha := M.plus.shift_graph hd (M.plus.area.symm (w + Complex.I • z))
  rw [M.plus.area.apply_symm_apply] at ha
  obtain ⟨u,hu,hu'⟩ := (shift Tc Complex.I).mem_graph_iff.mp ha
  obtain ⟨v,hv,hv'⟩ := (Tc).mem_graph_iff.mp he
  have h₀ : shift Tc Complex.I u = shift Tc Complex.I v := by
    change shift Tc Complex.I u = w + Complex.I • z at hu'
    change v.val = z at hv
    change Tc v = w at hv'
    rw [hu',shift_apply,hv,hv']
  exact hu.symm.trans ((congrArg Subtype.val ((M.selfAdjoint hd).2.2.1.1 h₀)).trans hv)

def readOne : G →L[ℂ] Hs 1 2 W :=
  M.plus.area.symm.toContinuousLinearMap.comp (operator D P + Complex.I • D.include₁ P.toPlane)

include hd in
theorem readOne_value (u : G) : write P zero_le_one (M.readOne u) = D.include₁ P.toPlane u :=
  M.closure_value hd (operator_graph hd u)

include hd in
theorem readOne_le (u : G) : ‖M.readOne u‖ ≤ 12 * ‖u‖ := by
  refine (M.plus.inverse_le (operator D P u + Complex.I • D.include₁ P.toPlane u)).trans ?_
  have he := norm_add_le (operator D P u) (Complex.I • D.include₁ P.toPlane u)
  rw [norm_smul,Complex.norm_I,one_mul] at he
  linarith only [he,operator_le hd u,include_le u]

def lift : G ≃L[ℂ] Hs 1 2 W :=
  ContinuousLinearEquiv.equivOfInverse M.readOne M.gradient.graphMap
    (fun u => D.include₁_injective P.toPlane hd.metric
      ((M.gradient.graphMap_value _).trans (M.readOne_value hd u)))
    (fun z => write_injective P zero_le_one
      ((M.readOne_value hd _).trans (M.gradient.graphMap_value z)))

theorem lift_apply (u : G) :
    Hs.physical zero_le_one (M.lift hd u) = read P (D.include₁ P.toPlane u) := by
  change Hs.physical zero_le_one (M.readOne u) = _
  rw [← write_read P,M.readOne_value hd]

theorem lift_le (u : G) : ‖M.lift hd u‖ ≤ 12 * ‖u‖ := M.readOne_le hd u

theorem unlift_le (z : Hs 1 2 W) : ‖(M.lift hd).symm z‖ ≤ (2+4*C) * ‖z‖ :=
  M.gradient.graphMap_le z

include M hd in
theorem domain : (Tc).domain = D.H1 P.toPlane := by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := LinearPMap.mem_domain_iff.mp hz
    refine ⟨M.gradient.graphMap (M.plus.area.symm (w + Complex.I • z)),?_⟩
    exact M.closure_value hd hw
  · rintro ⟨u,rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (operator_graph hd u)

include M hd in
theorem graph_le (u : G) :
    ‖u‖ ≤ (4 * (2+4*C)) * (‖D.include₁ P.toPlane u‖ + ‖operator D P u‖) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (M.gradient.bound 0)
  have he := M.unlift_le hd (M.lift hd u)
  rw [ContinuousLinearEquiv.symm_apply_apply] at he
  have hf : ‖M.lift hd u‖ ≤ 4 * (‖D.include₁ P.toPlane u‖ + ‖operator D P u‖) := by
    refine (M.plus.inverse_le (operator D P u + Complex.I • D.include₁ P.toPlane u)).trans ?_
    have ht := norm_add_le (operator D P u) (Complex.I • D.include₁ P.toPlane u)
    rw [norm_smul,Complex.norm_I,one_mul] at ht
    linarith only [ht]
  exact he.trans ((mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2+4*C)).trans_eq (by ring))

end Models
end Curvature.Optical.Massive.Graph
