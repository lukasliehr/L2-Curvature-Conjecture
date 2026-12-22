import Curvature.Optical.Negative.Rows.Codazzi

/-!
# Divergence of the outgoing shear

For `st:first-optical:fixed-ordinary:rows` contract the first and
third slots of the Codazzi equation in a prescribed orthonormal basis.
The ambient vacuum contraction has sign −β. The pure trace term
contributes half the screen differential of the expansion.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M} (b : Basis ι ℝ (ℝ × E))
    {e : Basis (Fin 2) ℝ (f.screen.fibre p).plane}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem outgoing_trace (hp : p ∈ O) (he : Observer.OrthoFrame (f.screen.fibre p).gamma e)
    (i : Fin 2) : (∑ j, a.smooth.four p (e j).val (e i).val (e j).val (f.L p)) =
      -oneFormEquiv _ (f.beta p) (e i).val := by
  letI := tangent_finite A p
  have hd : finrank ℝ (TangentSpace A p) = 4 := (tangent_finrank (I := A) p).trans f.dimension_four
  obtain ⟨B,hB,ht,hn,ha⟩ := Contraction.adapted (f.screen.validAt hp) he hd
  have hh := ScreenAlgebra.identities (f.weyl p) hB rfl
  have h : (∑ j, Bel.value (a.smooth.curvatureTensor p) (Bel.Null.axis B j) (Bel.Null.axis B i)
      (Bel.Null.axis B j) (Bel.Null.outgoing B)) = -Bel.Null.beta B (a.smooth.curvatureTensor p) i := by
    simp_rw [hh.beta]
    fin_cases i <;> simp [ScreenAlgebra.delta] <;> ring
  have hl : Bel.Null.outgoing B = f.L p := by rw [Bel.Null.outgoing,ht,hn]; rfl
  have hm : Bel.Null.incoming B = f.B p := by rw [Bel.Null.incoming,ht,hn]; rfl
  simp only [Bel.Null.beta,ha,hl,hm,curvature_value] at h
  rw [h,f.beta_apply]
  ring

private theorem gradient_symm (hp : p ∈ O) (x y z : (f.screen.fibre p).plane) :
    value (f.screen.screenDerivative b f.chi p) ![x.val,y.val,z.val] =
      value (f.screen.screenDerivative b f.chi p) ![x.val,z.val,y.val] := by
  letI := tangent_finite A p
  let X : TangentField (ℝ × E) (I × M) := fun _ => (x.val : ℝ × E)
  have he : X p = x.val := rfl
  obtain ⟨W,ho,hw,Y,Z,hp',hY,hZ,hy,hz⟩ := f.screen.local_pair hp y z
  have h : (fun q => value (f.chi q) ![Y q,Z q]) =ᶠ[𝓝 p]
      fun q => value (f.chi q) ![Z q,Y q] := by
    filter_upwards [ho.eventually_mem hp'] with q hq
    letI := tangent_finite A q
    rw [value_two, value_two]
    exact f.phase.chi_symm (hw hq) ⟨_,hY.2 q hq⟩ ⟨_,hZ.2 q hq⟩
  have hd : act X (fun q => value (f.chi q) ![Y q,Z q]) p =
      act X (fun q => value (f.chi q) ![Z q,Y q]) p :=
    DFunLike.congr_fun (h.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (X p)
  let dy : (f.screen.fibre p).plane :=
    ⟨f.screen.vectorDerivative X Y p, (f.screen.validAt hp).proj_mem _⟩
  let dz : (f.screen.fibre p).plane :=
    ⟨f.screen.vectorDerivative X Z p, (f.screen.validAt hp).proj_mem _⟩
  rw [← he, f.screen.screenDerivative_two b _ X x.property, f.screen.screenDerivative_two b _ X x.property,
    ← hy, ← hz, f.screen.derivative_two hp' (f.phase.isForm_chi b) hY hZ,
    f.screen.derivative_two hp' (f.phase.isForm_chi b) hZ hY, hd, hy, hz,
    f.phase.chi_symm hp dy z, f.phase.chi_symm hp y dz, add_comm]

theorem codazzi_entry (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.smooth.four p x.val y.val x.val (f.L p) =
      value (f.screen.screenDerivative b f.chi p) ![x.val,x.val,y.val] -
      value (f.screen.screenDerivative b f.chi p) ![y.val,x.val,x.val] -
      oneFormEquiv _ (f.kappa p) y.val * bilinear (f.chi p) x x +
      oneFormEquiv _ (f.kappa p) x.val * bilinear (f.chi p) y x := by
  letI := tangent_finite A p
  obtain ⟨W,ho,hw,X,Y,hp',hX,hY,hx,hy⟩ := f.screen.local_pair hp x y
  rw [f.gradient_symm b hp x x y, ← hx, ← hy,
    f.screen.screenDerivative_two b _ X (hX.2 p hp'), f.screen.screenDerivative_two b _ Y (hY.2 p hp')]
  exact f.codazzi_screen b hp' hX hY hX

theorem div_chi (hp : p ∈ O) (he : Observer.OrthoFrame (f.screen.fibre p).gamma e)
    (i : Fin 2) :
    f.screen.divergence b f.chi e (e i) = oneFormEquiv _ (f.screen.dP f.tau p) (e i).val -
      oneFormEquiv _ (f.beta p) (e i).val + f.tau p * oneFormEquiv _ (f.kappa p) (e i).val -
      oneFormEquiv _ (f.screen.dot f.chi f.kappa p) (e i).val := by
  letI := tangent_finite A p
  have ht : (∑ j, value (f.screen.screenDerivative b f.chi p)
      ![(e i).val,(e j).val,(e j).val]) = oneFormEquiv _ (f.screen.dP f.tau p) (e i).val := by
    let X : TangentField (ℝ × E) (I × M) := fun _ => ((e i).val : ℝ × E)
    have h : oneFormEquiv _ (f.screen.dP f.tau p) (e i).val = act X (f.screen.trace f.chi) p :=
      f.screen.dP_on _ _
    rw [h,f.screen.act_trace (f.phase.isForm_chi b) hp,f.screen.trace_sum hp he]

    exact Finset.sum_congr rfl fun j _ =>
      f.screen.screenDerivative_two b f.chi X (e i).property (e j).val (e j).val
  have hd : (∑ j, oneFormEquiv _ (f.kappa p) (e j).val * bilinear (f.chi p) (e i) (e j)) =
      oneFormEquiv _ (f.screen.dot f.chi f.kappa p) (e i).val := by
    rw [f.screen.dot_dual hp, (f.screen.validAt hp).sharpLeft_sum he, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h := f.outgoing_trace hp he i
  simp_rw [fun j => f.codazzi_entry b hp (e j) (e i)] at h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ht, hd, ← (f.traces hp he).1] at h
  rw [ScreenField.divergence]
  linarith only [h]

theorem div_chiHat (hp : p ∈ O) (he : Observer.OrthoFrame (f.screen.fibre p).gamma e)
    (i : Fin 2) :
    f.screen.divergence b f.chiHat e (e i) = oneFormEquiv _ (f.screen.dP f.tau p) (e i).val / 2 -
      oneFormEquiv _ (f.beta p) (e i).val + f.tau p * oneFormEquiv _ (f.kappa p) (e i).val -
      oneFormEquiv _ (f.screen.dot f.chi f.kappa p) (e i).val := by
  letI := tangent_finite A p
  have hd (j : Fin 2) :
      value (f.screen.screenDerivative b f.chiHat p) ![(e j).val,(e j).val,(e i).val] =
      value (f.screen.screenDerivative b f.chi p) ![(e j).val,(e j).val,(e i).val] -
        oneFormEquiv _ (f.screen.dP f.tau p) (e j).val / 2 * (if j = i then 1 else 0) := by
    let X : TangentField (ℝ × E) (I × M) := fun _ => ((e j).val : ℝ × E)
    have hx : X p = (e j).val := rfl
    have h : oneFormEquiv _ (f.screen.dP f.tau p) (e j).val = act X (f.screen.trace f.chi) p :=
      f.screen.dP_on _ _
    rw [h, f.screen.act_trace (f.phase.isForm_chi b) hp, ← hx,
      f.screen.screenDerivative_two b _ X (e j).property,
      f.screen.screenDerivative_two b _ X (e j).property, hx,
      show f.chiHat = f.screen.traceFree f.chi from rfl,
      f.screen.derivative_traceFree (f.phase.isForm_chi b) hp,
      f.screen.traceFree_apply f.dimension_four, he]
  rw [ScreenField.divergence]
  simp only [hd, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h := f.div_chi b hp he i
  rw [ScreenField.divergence] at h
  linarith only [h]

end Curvature.Optical.Negative
