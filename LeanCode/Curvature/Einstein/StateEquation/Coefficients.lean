import Curvature.Einstein.Reduction
import Curvature.Einstein.FilledRegions

/-!
# State coefficients on the filled region

Part 5, `st:fd029-6:state-equation`. The time and space blocks are
those of `Reduction`. The spatial operator acts on the entire
three-row gradient with its Euclidean norm. Its norm in the time
derivative estimate is the norm of this single linear map.
-/

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.StateEquation
open Reduction (E State A₀ A decode domain Extension)

abbrev Gradient := Sobolev.Gradient 3 State

def P (z : E) : Gradient →L[ℝ] State :=
  -(∑ j, (Reduction.P z j).comp (PiLp.proj 2 (fun _ : Fin 3 => State) j))

abbrev Q := Reduction.B

def T (z : E) : State →L[ℝ] State →L[ℝ] State :=
  (ContinuousLinearMap.compL ℝ State State State (A₀ z)).comp (Q z)

variable {z : E} {Λ : ℝ}

theorem P_apply (z : E) (Y : Gradient) :
    P z Y = -(∑ j, (A₀ z).inverse (A z j (Y j))) := by
  rw [P, _root_.neg_apply, _root_.sum_apply]
  rfl

theorem A₀_P (hz : z ∈ domain) (Y : Gradient) :
    A₀ z (P z Y) = -(∑ j, A z j (Y j)) := by
  rw [P_apply, map_neg, map_sum]
  simp only [(Reduction.invertible hz).self_apply_inverse]

theorem T_apply (z : E) (U V : State) : T z U V = A₀ z (Q z U V) := rfl

theorem T_symm (hz : z ∈ domain) (U V : State) : T z U V = T z V U :=
  congrArg (A₀ z) (Reduction.B_symm hz U V)

theorem T_diag (hz : z ∈ domain) (U : State) :
    T z U U = Reduction.timeRow (-Reduction.source z U) :=
  Reduction.A₀_B hz U

theorem T_formula (hz : z ∈ domain) (U V : State) :
    T z U V = (1/2:ℝ) • (Reduction.timeRow (-Reduction.source z (U+V)) -
      Reduction.timeRow (-Reduction.source z U) - Reduction.timeRow (-Reduction.source z V)) := by
  rw [← T_diag hz, ← T_diag hz, ← T_diag hz, map_add, map_add (T z),
    _root_.add_apply, _root_.add_apply, T_symm hz V U]
  module

theorem Q_apply (hz : z ∈ domain) (U V : State) :
    Q z U V = (A₀ z).inverse (T z U V) :=
  ((Reduction.invertible hz).inverse_apply_self _).symm

theorem P_smooth : ContDiffOn ℝ ∞ P domain := by
  unfold P
  simp only [← Finset.sum_neg_distrib]
  exact ContDiffOn.sum fun j _ => ((Reduction.P_smooth j).clm_comp contDiffOn_const).neg

private theorem post_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : E → V →L[ℝ] V} {H : E → V →L[ℝ] V →L[ℝ] V}
    (hL : ContDiffOn ℝ ∞ L domain) (hH : ContDiffOn ℝ ∞ H domain) :
    ContDiffOn ℝ ∞ (fun z => (ContinuousLinearMap.compL ℝ V V V (L z)).comp (H z)) domain :=
  ((ContinuousLinearMap.compL ℝ V V V).contDiff.comp_contDiffOn hL).clm_comp hH

theorem T_smooth : ContDiffOn ℝ ∞ T domain :=
  post_smooth (V := State) (L := A₀) (H := Q) Reduction.A₀_smooth Reduction.B_smooth

/-- All five families have smooth compactly supported extensions agreeing
on a neighbourhood of the filled region, with bounded jets at every order. -/
theorem extensions (hΛ : 1 ≤ Λ) :
    let K := decode ⁻¹' Filled.K Λ
    Extension K A₀ ∧ (∀ j, Extension K (fun z => A z j)) ∧
    Extension K P ∧ Extension K T ∧ Extension K Q :=
  ⟨Reduction.extension (Filled.region hΛ) Reduction.A₀_smooth,
    fun j => Reduction.extension (Filled.region hΛ) (Reduction.A_smooth j),
    Reduction.extension (Filled.region hΛ) P_smooth,
    Reduction.extension (Filled.region hΛ) T_smooth,
    Reduction.extension (Filled.region hΛ) Reduction.B_smooth⟩

private theorem scalar_lower (hΛ : 1 ≤ Λ) {w : Sym 4} (hw : w ∈ Filled.K Λ)
    (v : Wave.Eucl 5) :
    (2*Λ)⁻¹ * ‖v‖^2 ≤ ⟪v,(Frozen.scalarA₀ w.val).toEuclideanLin v⟫ := by
  obtain ⟨_,_,_,ht,hx⟩ := Filled.K_subset hΛ hw
  have hv : (2*Λ)⁻¹ ≤ -(w.val⁻¹ 0 0) := le_neg.mpr ht
  have hu : (2*Λ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [← real_inner_self_eq_norm_sq, Symmetric.inner_eq_dot, Symmetric.inner_eq_dot,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  obtain ⟨u,b,x,he⟩ := Frozen.coords_surjective v.ofLp
  have hs := hx (WithLp.toLp 2 x)
  rw [← real_inner_self_eq_norm_sq, Symmetric.inner_eq_dot, WithLp.ofLp_toLp] at hs
  rw [he, Frozen.scalarA₀_form, Frozen.coords_dot, ← sq, ← sq, ← add_assoc, mul_add, mul_add]
  exact add_le_add (add_le_add (mul_le_of_le_one_left (sq_nonneg _) hu)
    (mul_le_mul_of_nonneg_right hv (sq_nonneg _))) hs

theorem blocks (hΛ : 1 ≤ Λ) (hz : decode z ∈ Filled.K Λ) :
    IsSelfAdjoint (A₀ z) ∧ (∀ j, IsSelfAdjoint (A z j)) ∧
    ∀ U : State, (2*Λ)⁻¹ * ‖U‖^2 ≤ ⟪U,A₀ z U⟫ := by
  refine ⟨Reduction.A₀_symm z, Reduction.A_symm z, fun U => ?_⟩
  rw [Reduction.time_form, ← Reduction.inject_norm U, Frozen.A₀, Frozen.inner_tensor,
    Frozen.norm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => scalar_lower hΛ hz _

def C₁ (Λ : ℝ) : ℝ :=
  1 + sSup ((fun z => ‖P z‖) '' (decode ⁻¹' Filled.K Λ)) +
      sSup ((fun z => ‖Q z‖) '' (decode ⁻¹' Filled.K Λ))

private theorem norm_le_sup {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E → W} (hΛ : 1 ≤ Λ) (hz : decode z ∈ Filled.K Λ)
    (hf : ContDiffOn ℝ ∞ F domain) :
    ‖F z‖ ≤ sSup ((fun y => ‖F y‖) '' (decode ⁻¹' Filled.K Λ)) := by
  have hc := (hf.continuousOn.mono (Reduction.region_subset (Filled.region hΛ))).norm
  exact le_csSup ((Reduction.region_compact (Filled.region hΛ)).image_of_continuousOn hc).bddAbove
    (mem_image_of_mem _ hz)

theorem norm_bounds (hΛ : 1 ≤ Λ) (hz : decode z ∈ Filled.K Λ) :
    1 + ‖P z‖ + ‖Q z‖ ≤ C₁ Λ :=
  add_le_add (add_le_add le_rfl (norm_le_sup hΛ hz P_smooth))
    (norm_le_sup hΛ hz Reduction.B_smooth)

theorem estimate (hΛ : 1 ≤ Λ) (hz : decode z ∈ Filled.K Λ) (Y : Gradient) (U : State) :
    ‖P z Y + Q z U U‖ ≤ C₁ Λ * (‖Y‖ + ‖U‖^2) := by
  have hc := norm_bounds hΛ hz
  have hp : ‖P z‖ ≤ C₁ Λ := by linarith [norm_nonneg (Q z)]
  have hq : ‖Q z‖ ≤ C₁ Λ := by linarith [norm_nonneg (P z)]
  rw [mul_add, sq, ← mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((P z).le_of_opNorm_le hp _)
    ((Q z).le_of_opNorm₂_le_of_le hq le_rfl le_rfl))

end Curvature.Einstein.StateEquation
