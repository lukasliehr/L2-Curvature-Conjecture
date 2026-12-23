import Curvature.Optical.AngularGeometry.ShearTransport
import Curvature.Optical.Buffer.Angular.ShearHessian
import Curvature.Optical.Buffer.Angular.SpatialRule
import Curvature.Strategy.Provisional.ScreenJets.Fields

/-!
# The second order fields of a transported datum

For Lemma `st:fd152-3:screen-jets`. The derivatives which enter the tuples `𝓜` and `𝓔` are spatial
derivatives of the first order fields and products. On slice vectors
`d_Pτ = D_xτ∘Π`, `μ = -|χ|² - (d+ν)τ - 2D_xτ[V]`, `Bb = -bd - 2D_xb[V]`,
`∇_L^Pχ = -χ² - dχ - α`, `∇_L^Pζ = -χ·(κ̄+ζ) - β`, and on projected constant fields `y,z`
`(D_v^Pχ)(y,z) = ∂_v(χ(y,z)) - χ(Γ(v,y),z) - χ(y,Γ(v,z))`.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets

open Angular (Space Sphere)
open Chart (Form christoffel)
open Dispersive.Rays (TransportedDatum mu Bb dTau dTau_apply nablaL nablaP nablaP_apply joint_eval
  joint_const joint_chi joint_zeta)
open Function (update)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff SmoothFunction SmoothVector)
open Optical.Buffer (spatial_rule vector_of_contDiff cov_constant)
open Optical.MassiveShear (screen_tensor chi_screen zeta_screen DP_proj)
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (tau diff_slice joint_slab joint_tau joint_b ScreenFrame)
open Time (Domain)

variable {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S)
include ht

/-! ### Smoothness on the slices -/

theorem zeroth_contDiff : ContDiff ℝ ∞ fun y : Space => zeroth (coefficients T σ θ t y) :=
  contDiff_iff_contDiffAt.mpr fun y => (smooth_zeroth.contDiffAt (isOpen_regular.mem_nhds
    (coefficients_regular ht y))).comp y (coefficients_smooth ht).contDiffAt

theorem first_contDiff : ContDiff ℝ ∞ fun y : Space => first (state T σ θ t y) :=
  contDiff_iff_contDiffAt.mpr fun y => (smooth_first.contDiffAt
    ((isOpen_regular.prod isOpen_univ).mem_nhds ⟨coefficients_regular ht y,mem_univ _⟩)).comp y
      (state_smooth ht).contDiffAt

theorem chi_contDiff : ContDiff ℝ ∞ fun y : Space => chi (state T σ θ t y) :=
  (contDiff_fst.comp contDiff_snd).comp (first_contDiff T σ θ ht)

theorem zeta_contDiff : ContDiff ℝ ∞ fun y : Space => zeta (state T σ θ t y) :=
  (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).comp (first_contDiff T σ θ ht)

variable (x : Space)

theorem phase_proj (v : Space) :
    (T.phase σ).proj (t,x) θ (0,v) = (0,screen (coefficients T σ θ t x) v) :=
  T.phase_proj (p := (t,x)) ht (0,v)

omit θ σ in
/-- The spacetime differential on slice vectors. -/
theorem diff_space {f : Event → ℝ} (hf : SmoothFunction (Domain.closedInterval T.pos) Space f)
    {g : Space → ℝ} (hg : ∀ y, f (t,y) = g y) (v : Space) :
    diff (Domain.closedInterval T.pos) f (t,x) (0,v) = fderiv ℝ g x v := by
  rw [diff_slice hf (p := (t,x)) ht T.slab v,← show (fun y => f (t,y)) = g from funext hg]
  change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun y => f (t,y)) x : Space →L[ℝ] ℝ) v = _
  rw [mfderiv_eq_fderiv]
  rfl

/-! ### The trace and the null lapse -/

theorem dTau_eq (v : Space) : dTau (T.phase σ) (t,x) θ (0,v) =
    fderiv ℝ (fun y => trace (state T σ θ t y)) x (screen (coefficients T σ θ t x) v) := by
  rw [dTau_apply,phase_proj T σ θ ht x]
  exact diff_space T ht x (joint_slab (joint_tau (T.phase σ)) (mem_univ θ))
    (fun y => jet_tau T σ θ ht y) _

/-- `μ = -|χ|² - (d+ν)τ - 2D_xτ[V]`. -/
theorem mu_eq : mu (T.phase σ) (t,x) θ =
    -2 * fderiv ℝ (fun y => trace (state T σ θ t y)) x (unit (coefficients T σ θ t x)) -
      (input T σ θ).normSq (t,x) -
      (defect (state T σ θ t x) + nu (state T σ θ t x)) * trace (state T σ θ t x) := by
  have hz := mem_slab ht x
  have H := input_jet T σ θ
  obtain ⟨h₁,h₂⟩ := jet_defects H hz
  obtain ⟨h₃,h₄⟩ := jet_defect T σ θ ht x
  rw [jet_mass H hz (mem_univ θ),(input T σ θ).mass_eq hz (input_regular T σ θ ht x),
    input_N T σ θ ht x,input_tau T σ θ ht x,← h₁,← h₂,h₃,h₄,
    show (NormalFoliation.slice (input T σ θ).tau t : Space → ℝ) =
      fun y => trace (state T σ θ t y) from funext fun y => input_tau T σ θ ht y]

/-- `Bb = -bd - 2D_xb[V]`. -/
theorem Bb_eq : Bb (T.phase σ) (t,x) θ =
    -nullLapse (coefficients T σ θ t x) * defect (state T σ θ t x) -
      2 * fderiv ℝ (fun y => nullLapse (coefficients T σ θ t y)) x
        (unit (coefficients T σ θ t x)) := by
  have hz := mem_slab ht x
  have H := input_jet T σ θ
  rw [jet_incoming H hz,(input T σ θ).incoming_b hz (input_regular T σ θ ht x),
    input_N T σ θ ht x,input_b T σ θ ht x,← (jet_defects H hz).1,(jet_defect T σ θ ht x).1,
    show (NormalFoliation.slice (input T σ θ).b t : Space → ℝ) =
      fun y => nullLapse (coefficients T σ θ t y) from funext fun y => input_b T σ θ ht y]

/-! ### Derivatives along the generators -/

/-- `∇_L^Pχ = -χ² - dχ - α`. -/
theorem nablaL_chi (X Y : Event) :
    nablaL (T.phase σ) θ (fun q => T.chi σ q θ) (t,x) ![X,Y] =
      -T.slab.mul (t,x) ((T.phase σ).jet (t,x) θ).chi ((T.phase σ).jet (t,x) θ).chi X Y -
        ((T.phase σ).jet (t,x) θ).d * ((T.phase σ).jet (t,x) θ).chi X Y -
        (T.phase σ).alpha (t,x) θ X Y := by
  have h : nablaL (T.phase σ) θ (fun q => T.chi σ q θ) (t,x) ![X,Y] =
      (T.phase σ).DP₂ θ (fun p => ((T.phase σ).jet p θ).chi) (t,x) ((T.phase σ).L (t,x) θ) X Y := by
    rw [PositivePhase.DP₂,untwo_apply]
    rfl
  rw [h,PositivePhase.riccati (P := T.phase σ) (p := (t,x)) ht (mem_univ θ)]
  simp only [_root_.sub_apply,_root_.neg_apply,_root_.smul_apply,smul_eq_mul]

/-- `∇_L^Pζ = -χ·(κ̄+ζ) - β`. -/
theorem nablaL_zeta (X : Event) :
    nablaL (T.phase σ) θ (fun q => T.zeta σ q θ) (t,x) ![X] =
      -T.slab.mulV (t,x) ((T.phase σ).jet (t,x) θ).chi
        (((T.phase σ).jet (t,x) θ).U + ((T.phase σ).jet (t,x) θ).zeta) X -
        (T.phase σ).beta (t,x) θ X := by
  have h : nablaL (T.phase σ) θ (fun q => T.zeta σ q θ) (t,x) ![X] =
      (T.phase σ).DP₁ θ (fun p => ((T.phase σ).jet p θ).zeta) (t,x) ((T.phase σ).L (t,x) θ) X := by
    rw [PositivePhase.DP₁,unone_apply]
    rfl
  rw [h,PositivePhase.torsion (P := T.phase σ) (p := (t,x)) ht (mem_univ θ)]
  simp only [_root_.sub_apply,_root_.neg_apply]

/-! ### Section derivatives -/

/-- The normal component of a projected vector vanishes. -/
theorem normal_screen (v : Space) : T.slab.slice (t,x) (screen (coefficients T σ θ t x) v)
    (Optical.PhaseSlab.normal (T.phase σ) (t,x) θ) = 0 := by
  have h := ((T.phase σ).laws (p := (t,x)) ht (mem_univ θ)).pair_N (0,v)
  have h₁ : ((T.phase σ).jet (t,x) θ).proj (0,v) = (0,screen (coefficients T σ θ t x) v) :=
    phase_proj T σ θ ht x v
  rw [h₁] at h
  exact (T.slab.space_space (t,x) _ _).symm.trans h

/-- The spatial part of the covariant derivative of a constant field. -/
theorem cov_eq (v y : Space) : (T.slab.cov (t,x) (fun _ => ((0:ℝ),y)) ((0:ℝ),v)).2 =
    connection (state T σ θ t x) v y := by
  rw [cov_constant (p := (t,x)) ht v y,connection_eq T σ θ ht x]

/-- `(D_v^Pχ)(Πy,Πz) = ∂_v(χ(y',z')) - χ(Γ(v,y'),z') - χ(y',Γ(v,z'))` with the constant fields
`y' = Π(x)y` and `z' = Π(x)z`. -/
theorem DP_chi (v y z : Space) :
    (T.phase σ).DP θ (fun q => T.chi σ q θ) (t,x) (0,v) ![(0,y),(0,z)] =
      fderiv ℝ (fun y' => chi (state T σ θ t y')) x v (screen (coefficients T σ θ t x) y)
          (screen (coefficients T σ θ t x) z) -
        chi (state T σ θ t x) (connection (state T σ θ t x) v (screen (coefficients T σ θ t x) y))
          (screen (coefficients T σ θ t x) z) -
        chi (state T σ θ t x) (screen (coefficients T σ θ t x) y)
          (connection (state T σ θ t x) v (screen (coefficients T σ θ t x) z)) := by
  have hF := screen_tensor (chi_screen (T.phase σ)) (mem_univ θ)
  set Q := screen (coefficients T σ θ t x)
  let Y : Fin 2 → Event → Space := fun i _ => ![Q y,Q z] i
  have hY (i : Fin 2) : SmoothVector (Domain.closedInterval T.pos) fun q => ((0:ℝ),Y i q) :=
    vector_of_contDiff (contDiffOn_const (c := ((0:ℝ),![Q y,Q z] i)))
  have h := spatial_rule hF hY (p := (t,x)) ht (0,v)
  have h₁ (i : Fin 2) : T.slab.slice (t,x) (Y i (t,x))
      (Optical.PhaseSlab.normal (T.phase σ) (t,x) θ) = 0 := by
    fin_cases i
    · exact normal_screen T σ θ ht x y
    · exact normal_screen T σ θ ht x z
  simp only [h₁,zero_smul,sub_zero,Fin.sum_univ_two] at h
  have h₂ : (T.phase σ).DP θ (fun q => T.chi σ q θ) (t,x) (0,v) ![(0,y),(0,z)] =
      (T.phase σ).DP θ (fun q => T.chi σ q θ) (t,x) (0,v) fun i => (0,Y i (t,x)) := by
    rw [← DP_proj (P := T.phase σ) (p := (t,x)) ht (mem_univ θ)]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    · exact phase_proj T σ θ ht x y
    · exact phase_proj T σ θ ht x z
  have h₃ (m : Fin 2 → Event) : two ((T.phase σ).jet (t,x) θ).chi m =
      chi (state T σ θ t x) (m 0).2 (m 1).2 := jet_chi T σ θ ht x (m 0) (m 1)
  have h₄ : diff (Domain.closedInterval T.pos) (fun q => T.chi σ q θ fun i => (0,Y i q))
      (t,x) (0,v) = fderiv ℝ (fun y' => chi (state T σ θ t y')) x v (Q y) (Q z) := by
    have hs := joint_slab (joint_eval (joint_chi (P := T.phase σ)) fun i : Fin 2 =>
      joint_const (![Q y,Q z] i)) (mem_univ θ)
    refine (diff_space T ht x hs (g := fun y' => chi (state T σ θ t y') (Q y) (Q z))
      (fun y' => jet_chi T σ θ ht y' (0,Q y) (0,Q z)) v).trans ?_
    have hd := ((chi_contDiff T σ θ ht).differentiable (by simp) x).hasFDerivAt
    exact DFunLike.congr_fun ((hd.clm_apply (hasFDerivAt_const (Q y) x)).clm_apply
      (hasFDerivAt_const (Q z) x)).fderiv v |>.trans (by simp)
  rw [h₂,← h₄]
  refine eq_sub_of_add_eq (eq_sub_of_add_eq ?_)
  refine Eq.trans ?_ h.symm
  rw [h₃,h₃,Function.update_self,Function.update_of_ne one_ne_zero,Function.update_self,
    Function.update_of_ne zero_ne_one]
  have h₅ (y : Space) : (T.slab.cov (t,x) (fun _ => ((0:ℝ),y)) ((0:ℝ),v)).2 =
    connection (state T σ θ t x) v y := cov_eq T σ θ ht x v y
  change _ = _ + (chi (state T σ θ t x) (T.slab.cov (t,x) (fun _ => ((0:ℝ),Q y)) ((0:ℝ),v)).2
    (Q z) + chi (state T σ θ t x) (Q y) (T.slab.cov (t,x) (fun _ => ((0:ℝ),Q z)) ((0:ℝ),v)).2)
  rw [h₅,h₅,add_assoc]
  exact congrArg _ (add_comm _ _)

/-- `(D_v^Pζ)(Πy) = ∂_v(ζ(y')) - ζ(Γ(v,y'))` with the constant field `y' = Π(x)y`. -/
theorem DP_zeta (v y : Space) :
    (T.phase σ).DP θ (fun q => T.zeta σ q θ) (t,x) (0,v) ![(0,y)] =
      fderiv ℝ (fun y' => zeta (state T σ θ t y')) x v (screen (coefficients T σ θ t x) y) -
        zeta (state T σ θ t x)
          (connection (state T σ θ t x) v (screen (coefficients T σ θ t x) y)) := by
  have hF := screen_tensor (zeta_screen (T.phase σ)) (mem_univ θ)
  set Q := screen (coefficients T σ θ t x)
  have hY (_ : Fin 1) : SmoothVector (Domain.closedInterval T.pos) fun _ => ((0:ℝ),Q y) :=
    vector_of_contDiff (contDiffOn_const (c := ((0:ℝ),Q y)))
  have h := spatial_rule (Y := fun _ _ => Q y) hF hY (p := (t,x)) ht (0,v)
  have h₁ : T.slab.slice (t,x) (Q y) (Optical.PhaseSlab.normal (T.phase σ) (t,x) θ) = 0 :=
    normal_screen T σ θ ht x y
  simp only [h₁,zero_smul,sub_zero,Fin.sum_univ_one] at h
  have h₂ : (T.phase σ).DP θ (fun q => T.zeta σ q θ) (t,x) (0,v) ![(0,y)] =
      (T.phase σ).DP θ (fun q => T.zeta σ q θ) (t,x) (0,v) fun _ => (0,Q y) := by
    rw [← DP_proj (P := T.phase σ) (p := (t,x)) ht (mem_univ θ)]
    refine congrArg _ (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact phase_proj T σ θ ht x y
  have h₃ (m : Fin 1 → Event) : one ((T.phase σ).jet (t,x) θ).zeta m =
      zeta (state T σ θ t x) (m 0).2 := jet_zeta T σ θ ht x (m 0)
  have h₄ : diff (Domain.closedInterval T.pos) (fun q => T.zeta σ q θ fun _ => (0,Q y))
      (t,x) (0,v) = fderiv ℝ (fun y' => zeta (state T σ θ t y')) x v (Q y) := by
    have hs := joint_slab (joint_eval (joint_zeta (P := T.phase σ)) fun _ : Fin 1 =>
      joint_const (Q y)) (mem_univ θ)
    refine (diff_space T ht x hs (g := fun y' => zeta (state T σ θ t y') (Q y))
      (fun y' => jet_zeta T σ θ ht y' (0,Q y)) v).trans ?_
    have hd := ((zeta_contDiff T σ θ ht).differentiable (by simp) x).hasFDerivAt
    exact DFunLike.congr_fun (hd.clm_apply (hasFDerivAt_const (Q y) x)).fderiv v
      |>.trans (by simp)
  rw [h₂,← h₄]
  refine eq_sub_of_add_eq (Eq.trans ?_ h.symm)
  rw [h₃,Function.update_self,cov_eq T σ θ ht x v (Q y)]
  rfl

end Curvature.Strategy.Provisional.ScreenJets
