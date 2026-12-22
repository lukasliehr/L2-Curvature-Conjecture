import Curvature.Optical.CutTrace.Setting
import Curvature.Optical.CutTrace.Products
import Curvature.Optical.CutTrace.Increment

/-!
# Scalar multipliers supplied by the parameter chart

For `st:a16-null-curvature:trace` the coframe and frame matrices
are inverse. Differentiating this identity bounds all four coframe
derivatives by the coordinate derivatives of the given frame.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.Frame (basis SlabField Word)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η t : ℝ} (H : Hodge.Setting s E M) {z : Base}

local notation "W" => ClosedData.cylinder 0 s X

theorem smooth_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Base → V} (hf : ContDiffOn ℝ ∞ f W) (ht : t ∈ Icc 0 s) :
    ContDiff ℝ ∞ (fun x => f (t,x)) :=
  contDiffOn_univ.mp (hf.comp (f := fun x => (t,x))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ClosedData.mem ht))

theorem coefficient_smooth (i j : Pair) : ContDiffOn ℝ ∞ (coefficient H i j) W :=
  (H.γ_smooth.clm_apply contDiffOn_const).clm_apply (H.parallel.smooth j)

theorem entry_smooth (i j : Pair) : ContDiffOn ℝ ∞ (entry H i j) W :=
  (EuclideanSpace.proj j : X →L[ℝ] ℝ).contDiff.comp_contDiffOn (H.parallel.smooth i)

theorem frameExpansion (hz : z ∈ W) (u : X) :
    u = ∑ i, H.γ z u (H.e z.1 z.2 i) • H.e z.1 z.2 i := by
  have he := (H.e z.1 z.2).sum_repr u
  simp_rw [← (H.ortho hz).coord] at he
  exact he.symm

theorem coefficient_axis (hz : z ∈ W) (i : Pair) :
    ∑ j, coefficient H i j z • H.e z.1 z.2 j = basis i :=
  (frameExpansion H hz _).symm

theorem coframe_frame (hz : z ∈ W) (i j : Pair) :
    ∑ r, coefficient H i r z * entry H r j z = if i = j then 1 else 0 := by
  have he := congrArg (EuclideanSpace.proj j : X →L[ℝ] ℝ) (coefficient_axis H hz i)
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  refine he.trans ?_
  change (basis i) j = _
  simp [basis,eq_comm]

theorem frame_coframe (hz : z ∈ W) (i j : Pair) :
    ∑ r, entry H i r z * coefficient H r j z = if i = j then 1 else 0 := by
  have he := congrArg (fun x : X => H.γ z x (H.e z.1 z.2 j))
    (Sobolev.sum_coord_axis (H.e z.1 z.2 i))
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul] at he
  have hb (k : Pair) : Sobolev.axis k = basis k := by simp [basis,Sobolev.axis]
  simp only [hb] at he
  exact he.trans (H.ortho hz i j)

theorem frameDerivative_nonneg (t : ℝ) (x : X) : 0 ≤ frameDerivative H t x :=
  Real.sqrt_nonneg _

theorem entry_bound (t : ℝ) (x : X) (i j : Pair) :
    ‖fderiv ℝ (fun y => entry H i j (t,y)) x‖ ≤ frameDerivative H t x := by
  apply Real.le_sqrt_of_sq_le
  refine (Finset.single_le_sum (f := fun r => ‖fderiv ℝ (fun y => entry H i r (t,y)) x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun k => ∑ r,
    ‖fderiv ℝ (fun y => entry H k r (t,y)) x‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem coframe_derivative (ht : t ∈ Icc 0 s) (x u : X) (i j : Pair) :
    fderiv ℝ (fun y => coefficient H i j (t,y)) x u =
      -∑ a, ∑ b, coefficient H i a (t,x) *
        fderiv ℝ (fun y => entry H a b (t,y)) x u * coefficient H b j (t,x) := by
  let c (a b) := fun y => coefficient H a b (t,y)
  let e (a b) := fun y => entry H a b (t,y)
  have hc (a b) : DifferentiableAt ℝ (c a b) x :=
    (smooth_slice (coefficient_smooth H a b) ht).differentiable (by simp) x
  have he (a b) : DifferentiableAt ℝ (e a b) x :=
    (smooth_slice (entry_smooth H a b) ht).differentiable (by simp) x
  have h (a : Pair) :
      ∑ b, c i a x * fderiv ℝ (e a b) x u * c b j x =
        -∑ b, c i a x * e a b x * fderiv ℝ (c b j) x u := by
    have hh : (fun y => ∑ b, e a b y * c b j y) = fun _ => if a = j then (1:ℝ) else 0 :=
      funext fun _ => frame_coframe H (ClosedData.mem ht) a j
    have hd := DFunLike.congr_fun (congrArg (fun F : X → ℝ => fderiv ℝ F x) hh) u
    rw [fderiv_fun_sum (A := fun b y => e a b y * c b j y) (fun b _ => (he a b).mul (hc b j)),sum_apply,
      fderiv_const_apply,zero_apply] at hd
    simp only [fderiv_fun_mul (he a _) (hc _ j),add_apply,smul_apply,smul_eq_mul] at hd
    simp only [Fin.sum_univ_two] at hd ⊢
    linear_combination c i a x * hd
  change fderiv ℝ (c i j) x u = -∑ a, ∑ b,
    c i a x * fderiv ℝ (e a b) x u * c b j x
  simp_rw [h]
  rw [Finset.sum_neg_distrib,neg_neg,Finset.sum_comm]
  have hi (b) : ∑ a, c i a x * e a b x = if i = b then 1 else 0 :=
    coframe_frame H (ClosedData.mem ht) i b
  simp only [← Finset.sum_mul,hi,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]

namespace Assumptions

variable {H} {P : Planar.Geometry K s} (h : Assumptions H P η)
theorem one_le (_h : Assumptions H P η) : 1 ≤ K := (P.P 0).one_le

include h

theorem pos : 0 < K := zero_lt_one.trans_le h.one_le

theorem frame_norm (hz : z ∈ W) (i : Pair) : ‖H.e z.1 z.2 i‖ ≤ K := by
  have hb := ((P.P z.1).bounds z.2 (H.e z.1 z.2 i)).1
  rw [h.metric z hz,H.parallel.ortho z.1 hz.1 _ i i,if_pos rfl] at hb
  have hh := (inv_mul_le_iff₀ h.pos).mp hb
  apply le_of_sq_le_sq _ h.pos.le
  exact hh.trans (by nlinarith only [h.one_le])

theorem coefficient_norm (hz : z ∈ W) (u : X) (i : Pair) :
    |H.γ z u (H.e z.1 z.2 i)| ≤ K * ‖u‖ := by
  have hh := ((P.P z.1).bounds z.2 u).2
  rw [h.metric z hz,show H.γ z u u = ∑ j, (H.γ z u (H.e z.1 z.2 j)) ^ 2 from by
    simpa only [← (H.ortho hz).coord,ContinuousLinearMap.toBilinForm_apply] using (H.ortho hz).squared u] at hh
  apply le_of_sq_le_sq _ (mul_nonneg h.pos.le (norm_nonneg _))
  rw [sq_abs,mul_pow]
  exact ((Finset.single_le_sum (f := fun j => (H.γ z u (H.e z.1 z.2 j)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hh).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [h.one_le]) (sq_nonneg _))

theorem coefficient_bound (hz : z ∈ W) (i j : Pair) :
    |coefficient H i j z| ≤ K := by
  have hh : ‖basis i‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i
  exact (h.coefficient_norm hz (basis i) j).trans_eq (by rw [hh,mul_one])

theorem entry_coeff (ht : t ∈ Icc 0 s) (i j : Pair) :
    Coefficient (fun x => entry H i j (t,x)) K := by
  refine ⟨smooth_slice (entry_smooth H i j) ht,fun x => ?_,
    (eLpNorm_mono (g := frameDerivative H t) (fun x => ?_)).trans (h.de t ht)⟩
  · rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (H.e t x i) j).trans (h.frame_norm (z := (t,x)) (ClosedData.mem ht) i)
  rw [Real.norm_of_nonneg (frameDerivative_nonneg H t x)]
  exact entry_bound H t x i j

theorem dual_gradient (ht : t ∈ Icc 0 s) (x : X) (i j : Pair) :
    ‖fderiv ℝ (fun y => coefficient H i j (t,y)) x‖ ≤ 4*K^2 * frameDerivative H t x := by
  have hp := h.pos
  have hn := frameDerivative_nonneg H t x
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [coframe_derivative H ht, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Pair, ∑ _ : Pair, K * (frameDerivative H t x * ‖u‖) * K := by
      refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul,norm_mul,Real.norm_eq_abs (coefficient _ _ _ _),Real.norm_eq_abs (coefficient _ _ _ _)]
      refine mul_le_mul (mul_le_mul (h.coefficient_bound (z := (t,x)) (ClosedData.mem ht) i a) ?_
        (norm_nonneg _) hp.le) (h.coefficient_bound (z := (t,x)) (ClosedData.mem ht) b j) (abs_nonneg _)
        (by positivity)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (entry_bound H t x a b) (norm_nonneg _))
    _ = _ := by simp only [Fin.sum_univ_two]; ring

theorem dual_coeff (ht : t ∈ Icc 0 s) (i j : Pair) :
    Coefficient (fun x => coefficient H i j (t,x)) (K + 4*K^3) := by
  have hp := h.pos
  refine ⟨smooth_slice (coefficient_smooth H i j) ht,fun x =>
    (h.coefficient_bound (z := (t,x)) (ClosedData.mem ht) i j).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume)
    (f := fderiv ℝ (fun y => coefficient H i j (t,y))) (g := frameDerivative H t)
    (c := 4*K^2) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (frameDerivative_nonneg H t x)]
      exact h.dual_gradient ht x i j) 2
  exact (hh.trans (mul_le_mul_right (h.de t ht) _)).trans (by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hp]))

end Assumptions
end Curvature.Optical.CutTrace
