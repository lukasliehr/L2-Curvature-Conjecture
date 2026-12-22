import Curvature.Optical.CutRows.Splitting

/-!
# Curvature of the null normal plane

For `st:closure-frame:cut` keep the two orders of the scalar product
of the null second forms distinct. The symmetric torsion product drops
out of the commutator. The added differential of log b contributes a
symmetric Hessian, including at a time face.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutRows

open Chart CutAmbient CutLevel NormalFoliation
open Tensor (oneFormEquiv)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

attribute [local instance] CutLevel.finite

variable {C : CutLevel E M} {t v : ℝ} {Q : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s} (R : C.Realization t A Q L)
    {e : Basis (Fin 2) ℝ (C.tangent p)}

local notation "z₀" => atCut t A p
local notation "Z" => ℝ × E

theorem projected_pair (he : Observer.OrthoFrame (C.γ v p).toBilinForm e) (u w : Z) :
    Q.g z₀ (R.π u) w = ∑ i, Q.g z₀ u (R.push (e i)) * Q.g z₀ w (R.push (e i)) := by
  obtain ⟨x,hx⟩ := R.π_range u
  let y := R.frame.symm x
  have hy : R.push y = R.π u := (R.lift_eq x).trans hx.symm
  have hc (i : Fin 2) : e.repr y i = Q.g z₀ u (R.push (e i)) := by
    rw [← he.coord,ContinuousLinearMap.toBilinForm_apply,← push_pair R,hy,pair_projection]
  have hw : R.π u = ∑ i, e.repr y i • R.push (e i) := by
    let j := R.linear.toLinearMap.comp (s.plane.subtype.comp L.e.toLinearMap)
    have h := congrArg j (e.sum_repr y)
    simp only [map_sum,map_smul] at h
    exact hy.symm.trans h.symm
  rw [Q.block.ambient.symm _ (mem_box R),hw,map_sum]
  simp only [map_smul,smul_eq_mul,hc]

variable [FiniteDimensional ℝ V] {o : Orientation ℝ V Slot}

theorem area_eq (he : L.PositiveFrame o e) (i j : Fin 2) :
    L.ε o (e i) (e j) = Bel.Null.J i j := by
  obtain ⟨ha,hv⟩ := L.mapped_frame he
  obtain ⟨b,hb,hT,hN,hx⟩ := Contraction.adapted L.valid ha L.dim
  have ho : b.orientation = o := ScreenAlgebra.orientation hb (by rw [hT,hN,hx,hx,hv])
  have hi := ScreenAlgebra.epsilon_eq hb ho i j
  rw [ScreenAlgebra.epsilon,hT,hN,hx,hx] at hi
  exact (L.ε_apply _ _ _).trans hi

theorem curl_entry (he : L.PositiveFrame o e) (k : C.CovField v 1) :
    L.curl o k e = oneFormEquiv _ (C.covariant k p (e 0)) (e 1) -
      oneFormEquiv _ (C.covariant k p (e 1)) (e 0) := by
  simp only [Lift.curl,area_eq he,Fin.sum_univ_two]
  norm_num [Bel.Null.J]
  ring

namespace Model

variable {R} {F : Tensor V 0 4} {f : Fields C v} (m : Model R F f)
include m

theorem mixed_product (he : Observer.OrthoFrame (C.γ v p).toBilinForm e) (x y : C.tangent p) :
    Q.g z₀ (D Q.g Q.L z₀ (R.push y)) (D Q.g Q.B z₀ (R.push x)) =
      (∑ i, bilinear (f.χ p) y (e i) * bilinear (f.χBar p) x (e i)) +
        2 * oneFormEquiv _ (f.κ p) x * oneFormEquiv _ (f.κ p) y := by
  obtain ⟨hy,_,hyl,_⟩ := m.normal_deriv y
  obtain ⟨_,hx,_,hxb⟩ := m.normal_deriv x
  rw [m.pair_split,projected_pair R he,hy,hx,hyl,hxb]
  simp only [two_value R m.outgoing,two_value R m.incoming,Box.second_apply]
  ring

theorem derivative_LB (x y : C.tangent p) :
    fderiv ℝ (fun z => Q.g z (D Q.g Q.L z (R.push y)) (Q.B z)) z₀ (R.push x) =
      2 * (oneFormEquiv _ (C.covariant f.κ p x) y + oneFormEquiv _ (f.κ p) (conn R x y)) := by
  letI := FiniteDimensional.complete ℝ E
  have h₁ := (((Q.block.ambient.smooth.clm_apply
    ((D_smooth Q.block.ambient Q.L_smooth).clm_apply (contDiffOn_const (c := R.push y)))).clm_apply
    Q.B_smooth).contDiffAt (Q.isOpen.mem_nhds (mem_box R))).differentiableAt (by simp)
  have h₂ := ((Q.torsion_smooth.clm_apply (contDiffOn_const (c := R.push y))).contDiffAt
    (Q.isOpen.mem_nhds (mem_box R))).differentiableAt (by simp)
  have he := derivative_eq R h₁ (h₂.const_mul 2) (fun u hu => by
    rw [vector_horizontal R y]
    exact (Q.normal_rows m.unit hu _).2.2.1) x
  rw [he,fderiv_const_mul h₂,smul_apply,smul_eq_mul,derivative_one R Q.torsion_smooth m.torsion]

private theorem derivative_corrected (x y : C.tangent p) :
    oneFormEquiv _ (C.covariant f.ζ p x) y + oneFormEquiv _ (f.ζ p) (conn R x y) =
      oneFormEquiv _ (C.covariant f.κ p x) y + oneFormEquiv _ (f.κ p) (conn R x y) +
        fderiv ℝ (fderiv ℝ (Real.log ∘ Q.b)) z₀ (R.push x) (R.push y) := by
  have h := derivative_one R (Q.torsion_smooth.add Q.logD_smooth) m.corrected x y
  have h₁ := ((Q.torsion_smooth.clm_apply (contDiffOn_const (c := R.push y))).contDiffAt
    (Q.isOpen.mem_nhds (mem_box R))).differentiableAt (by simp)
  have h₂ := (Q.logD_smooth.contDiffAt (Q.isOpen.mem_nhds (mem_box R))).differentiableAt (by simp)
  have he := h₁.hasFDerivAt.add (hasFDerivAt_eval h₂.hasFDerivAt (R.push y))
  rw [← h,← derivative_one R Q.torsion_smooth m.torsion]
  exact DFunLike.congr_fun he.fderiv (R.push x)

theorem curl_zeta (he : L.PositiveFrame o e) : L.curl o f.κ e = L.curl o f.ζ e := by
  have h₁ := m.derivative_corrected (e 0) (e 1)
  have h₂ := m.derivative_corrected (e 1) (e 0)
  rw [conn_symm R (e 1) (e 0)] at h₂
  have hs := (Q.log_smooth.contDiffAt (Q.isOpen.mem_nhds (mem_box R))).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hs := hs.isSymmSndFDerivAt
    (by simp) (R.push (e 0)) (R.push (e 1))
  rw [curl_entry he,curl_entry he]
  linarith only [h₁,h₂,hs]

theorem normal_equation (he : L.PositiveFrame o e) :
    Bel.value F (L.e (e 0)).val (L.e (e 1)).val (s.T - s.N) (s.T + s.N) =
      2 * L.curl o f.κ e + ∑ i, ∑ j, ∑ k, L.ε o (e i) (e j) *
        bilinear (f.χ p) (e i) (e k) * bilinear (f.χBar p) (e j) (e k) := by
  letI := FiniteDimensional.complete ℝ E
  rw [m.curvature,m.incoming_eq,m.outgoing_eq]
  change curvatureValue Q.g z₀ (R.push (e 0)) (R.push (e 1)) (Q.B z₀) (Q.L z₀) = _
  rw [pair_commutator Q.block.ambient (mem_box R) _ _ Q.L_smooth Q.B_smooth,
    m.derivative_LB,m.derivative_LB,m.mixed_product he.1,m.mixed_product he.1,
    conn_symm R (e 1) (e 0),curl_entry he]
  norm_num [area_eq he,Fin.sum_univ_two,Bel.Null.J]
  ring

theorem ricci (he : L.PositiveFrame o e) (hw : Bel.IsWeyl s.flat F) :
    (L.signed o F).sigma = L.curl o f.κ e +
      (∑ i, ∑ j, ∑ k, L.ε o (e i) (e j) * bilinear (f.χ p) (e i) (e k) *
        bilinear (f.χBar p) (e j) (e k)) / 2 := by
  have h := (L.slots he hw).dual
  change Bel.value F (L.e (e 0)).val (L.e (e 1)).val (s.T - s.N) (s.T + s.N) =
    2 * (L.signed o F).sigma at h
  rw [m.normal_equation he] at h
  linarith only [h]

end Model
end Curvature.Optical.CutRows
